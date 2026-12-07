import MathNote.PDE.Ch05.S05h_KderTrace
import MathNote.PDE.Ch05.S05g_ZeroTrace
import MathNote.PDE.Ch05.S04y_PatchK
import MathNote.PDE.Ch05.S04o_Cycle

/-!
# 第 5 章 §5.5 (iii)⊇ 的拼接（`ker T_k ⊆ W^{k,p}_0(U)`）

对应 LaTeX：`contents/Chapter-05/section-05.tex`，Step 5（第 360–483 行）与
Step 8（第 752–837 行）。

## 本文件按笔记顺序编排的五段

1. **Step 5 第一段**（`eq:ch05-证明-um分量` → `eq:ch05-证明-vim迹`，第 461–467 行）：
   由 `T_k u = 0` 得 `D^β u_m|_{∂U} → 0`（`|β| ≤ k-1`），再用 Leibniz 公式得
   `D^α(ζ_i u_m)|_{∂U} → 0`（`|α| ≤ k-1`）；
2. **Step 5 第二段**（第 468–495 行）：打磨成 `T_k^+ v_i = 0` 的 admissible 序列；
3. **Step 5 第三段**：`v_i` 在半空间上的全局弱可导性（`MemXm` 的 `W` 部分）；
4. **Step 8 第一段**（`eq:ch05-证明-i0`，第 382–397 行）：`i = 0` 的内部片
   `ζ₀u ∈ W^{k,p}_0(U)`；
5. **Step 8 第二段**（`eq:ch05-证明-cutoff` 至 `eq:ch05-证明-包含2`，第 668–721 行）：
   拉平覆盖、乘截断回 `C_c^∞`、单位分解求和。

**本文件完成第 1 段与第 4 段的 i = 0 内部片**；第 2、3、5 段与第 4 段的
另外两小段（乘截断回 C_c^∞、单位分解求和）由 `S05m_Push.lean`–`S05r_End.lean` 完成。

## 与 `S05h_KderTrace.lean` 的分工

`S05h` 给出 Step 5 的**分析内核**：曲面测度换算（`SurfaceAreaFormula`，笔记引用、
未证明的 Hausdorff 面积公式）与边界链式法则（`ext_iterDeriv_comp_eq_sum_chart`），
以及局部结论 `tendsto_eLpNorm_iterDeriv_comp`。本文件在其上做**拼接**。
-/

open MeasureTheory Measure Filter
open scoped Topology ENNReal Pointwise

set_option maxHeartbeats 1600000
set_option linter.unusedVariables false

namespace LeanProject.PDE

variable {n : ℕ}

/-! ## 一、Step 5 第一段：`T_k u = 0` ⟹ `ζ u_m` 的各阶边界迹消失

笔记第 461–467 行：

> 由 `eq:ch05-证明-um迹`，对每个 `|β| ≤ k-1`，`D^β u_m|_{∂U} → 0` 于 `L^p(∂U;σ)`。
> 由 Leibniz 公式与 `eq:ch05-证明-um分量`，对每个 `|α| ≤ k-1`，
> `D^α(ζ_i u_m)|_{∂U} = Σ_{γ≤α} C(α,γ) D^γζ_i|_{∂U} D^{α-γ}u_m|_{∂U} → 0`
> 于 `L^p(∂U;σ)`。

`eq:ch05-证明-um迹`（即 `T_k` 的连续性，笔记 `(2)`）把 `T_k u = 0` 转成
`D^β u_m|_{∂U} → 0`；这一步作为假设 `hvan` 传入。本节证明的正是**由它到
`D^α(ζ_i u_m)|_{∂U} → 0`** 的那一步，即显示式 `eq:ch05-证明-vim迹`：
有限和，每项是「`∂U` 上有界的因子」乘「`L^p(∂U;σ)` 中趋于零的因子」。 -/

/-- **Leibniz 展开的逐项控制**（`eq:ch05-证明-vim迹` 的逐项估计）。

`D^α(ζ·f) = Σ_σ D^{subIdx α σ}ζ · D^{subIdx α (cmask σ)}f`
（`ext_iterDeriv_mul_eq_leib`，即笔记 `(eq:ch05-复合显式)` 在乘积情形的特例），
每一项的 `L^p(∂U;σ)` 半范数被 `M·‖D^{subIdx α (cmask σ)}f‖_{L^p(∂U;σ)}` 控制，
其中 `M` 是 `ζ` 在展开中出现的各阶导数的界。 -/
theorem eLpNorm_iterDeriv_mul_leib_le {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (traceRn n)} {α : MultiIndex n} {ζ : traceRn n → ℝ}
    (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (σ : Mask α) (x : traceRn n), |iterDeriv ζ (subIdx α σ) x| ≤ M)
    {f : traceRn n → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) :
    eLpNorm (iterDeriv (fun x => ζ x * f x) α) p (traceSurfaceMeasure U)
      ≤ ∑ σ : Mask α,
          ENNReal.ofReal M * eLpNorm (iterDeriv f (subIdx α (cmask σ))) p
            (traceSurfaceMeasure U) := by
  classical
  have hpoint : iterDeriv (fun x => ζ x * f x) α
      = fun x => ∑ σ : Mask α,
          iterDeriv ζ (subIdx α σ) x * iterDeriv f (subIdx α (cmask σ)) x := by
    rw [ext_iterDeriv_mul_eq_leib hζ hf α, leib_fun_eq]
  rw [hpoint]
  have hsum_eq : (fun x => ∑ σ : Mask α,
        iterDeriv ζ (subIdx α σ) x * iterDeriv f (subIdx α (cmask σ)) x)
      = ∑ σ : Mask α,
          fun x => iterDeriv ζ (subIdx α σ) x * iterDeriv f (subIdx α (cmask σ)) x := by
    funext x
    rw [Finset.sum_apply]
  rw [hsum_eq]
  refine (eLpNorm_sum_le (p := p) (μ := traceSurfaceMeasure U)
    (f := fun σ x => iterDeriv ζ (subIdx α σ) x * iterDeriv f (subIdx α (cmask σ)) x)
    hp1).trans ?_
  refine Finset.sum_le_sum (fun σ _ => ?_)
  have hψ : AEStronglyMeasurable (fun x => iterDeriv ζ (subIdx α σ) x)
      (traceSurfaceMeasure U) :=
    ((contDiff_iterDeriv hζ (subIdx α σ)).continuous).aestronglyMeasurable
  have hf' : AEStronglyMeasurable (fun x => iterDeriv f (subIdx α (cmask σ)) x)
      (traceSurfaceMeasure U) :=
    ((contDiff_iterDeriv hf (subIdx α (cmask σ))).continuous).aestronglyMeasurable
  exact ext_eLpNorm_mul_le_of_bound hM0 hf' hψ
    (Filter.Eventually.of_forall (fun x => hM σ x))

/-- **`eq:ch05-证明-vim迹`**：由 `D^β u_m|_{∂U} → 0`（`|β| ≤ k-1`）得
`D^α(ζ u_m)|_{∂U} → 0`（`|α| ≤ k-1`），其中 `ζ` 是任一光滑函数。

笔记原文（第 461–467 行）：
`D^α(ζ_i u_m)|_{∂U} = Σ_{γ≤α} C(α,γ) D^γζ_i|_{∂U} D^{α-γ}u_m|_{∂U} → 0`
—— 有限和，每项「有界因子 × 趋于零的因子」。 -/
theorem tendsto_eLpNorm_iterDeriv_mul_leib {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (traceRn n)} {α : MultiIndex n} {ζ : traceRn n → ℝ}
    (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ (σ : Mask α) (x : traceRn n), |iterDeriv ζ (subIdx α σ) x| ≤ M)
    {k : ℕ} {f : ℕ → traceRn n → ℝ} (hf : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (f m))
    (hvan : ∀ β : MultiIndex n, β.length ≤ k - 1 →
      Tendsto (fun m => eLpNorm (iterDeriv (f m) β) p (traceSurfaceMeasure U)) atTop (nhds 0))
    (hα : α.length ≤ k - 1) :
    Tendsto (fun m => eLpNorm (iterDeriv (fun x => ζ x * f m x) α) p
      (traceSurfaceMeasure U)) atTop (nhds 0) := by
  classical
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Mask α)),
      Tendsto (fun m => ENNReal.ofReal M * eLpNorm (iterDeriv (f m) (subIdx α (cmask σ))) p
        (traceSurfaceMeasure U)) atTop (nhds 0) := by
    intro σ _
    refine tendsto_const_mul_zero ENNReal.ofReal_lt_top ?_
    exact hvan (subIdx α (cmask σ)) (le_trans (subIdx_length_le α (cmask σ)) hα)
  have hS : Tendsto (fun m => ∑ σ : Mask α,
      ENNReal.ofReal M * eLpNorm (iterDeriv (f m) (subIdx α (cmask σ))) p
        (traceSurfaceMeasure U)) atTop (nhds 0) :=
    tendsto_finset_sum_zero _ hterm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS
    (fun _ => bot_le) (fun m => ?_)
  exact eLpNorm_iterDeriv_mul_leib_le hp1 hζ hM0 hM (hf m)

/-- **`eq:ch05-证明-vim迹`（`ζ ∈ C_c^∞` 的实用形式）**：

截断函数 `ζ` 光滑紧支撑时，Leibniz 展开中出现的各阶导数都有界
（`ext_exists_abs_bound_of_continuous`），故所需的 `M` 自动存在：取 `M := Σ_σ M_σ`。
这正是 Step 5 中 `ζ_i ∈ C_c^∞(W_i)` 的情形。 -/
theorem tendsto_eLpNorm_iterDeriv_mul_cutoff {p : ℝ≥0∞} (hp1 : 1 ≤ p)
    {U : Set (traceRn n)} {α : MultiIndex n} {ζ : traceRn n → ℝ}
    (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ) (hζc : HasCompactSupport ζ)
    {k : ℕ} {f : ℕ → traceRn n → ℝ} (hf : ∀ m, ContDiff ℝ (↑(⊤ : ℕ∞)) (f m))
    (hvan : ∀ β : MultiIndex n, β.length ≤ k - 1 →
      Tendsto (fun m => eLpNorm (iterDeriv (f m) β) p (traceSurfaceMeasure U)) atTop (nhds 0))
    (hα : α.length ≤ k - 1) :
    Tendsto (fun m => eLpNorm (iterDeriv (fun x => ζ x * f m x) α) p
      (traceSurfaceMeasure U)) atTop (nhds 0) := by
  classical
  choose M hM0 hM using fun σ : Mask α =>
    ext_exists_abs_bound_of_continuous
      (contDiff_iterDeriv hζ (subIdx α σ)).continuous
      (hasCompactSupport_iterDeriv hζc (subIdx α σ))
  refine tendsto_eLpNorm_iterDeriv_mul_leib (U := U) hp1 hζ
    (M := ∑ σ : Mask α, M σ) (Finset.sum_nonneg (fun σ _ => hM0 σ)) (fun σ x => ?_)
    hf hvan hα
  exact (hM σ x).trans (Finset.single_le_sum (f := M) (fun i _ => hM0 i)
    (Finset.mem_univ σ))

/-! ## 二、Step 8 第一段：`i = 0` 的内部片（`eq:ch05-证明-i0`，第 382–397 行）

笔记：`spt ζ₀u ⊂⊂ W₀ ⊂⊂ U`，令 `V₀` 为 `ζ₀u` 到 `ℝⁿ` 的零延拓，取磨光子 `η_ε`
（`0 < ε < dist(spt ζ₀u, ∂U)`），则 `V₀,ε := η_ε * V₀ → V₀` 于 `W^{k,p}(ℝⁿ)`，
且 `spt V₀,ε ⊆ spt ζ₀u + B(0,ε) ⊂ U`，故 `V₀,ε ∈ C_c^∞(U)`，于是 `ζ₀u ∈ W^{k,p}_0(U)`。

Lean 侧写成一般形式（笔记的论证对「光滑、紧支撑于 `U` 内的截断」逐字相同，
不限于 `ζ₀`）：`ζ ∈ C_c^∞`、`tsupport ζ ⊆ U`、`u ∈ W^{k,p}(U)` ⟹ `ζu ∈ W^{k,p}_0(U)`。

证明分三步：

1. **Leibniz**：`ζu` 的局部弱导数由 `leib ζ (cbJet hu ·)` 给出
   （`extHasWeakDerivMultiOn_leib_of_hasCompactSupport`）；
2. **升为全空间载体**：`ζu` 紧支撑且 `tsupport (ζu) ⊆ U`，用
   `extMemWkpOnLoc.memWkpOn_of_hasCompactSupport`；
3. **磨光逼近**：`exists_testFunction_approx_of_hasCompactSupport_subset` 直接给出
   试验函数列（其磨光半径由 `dist(tsupport, ∂U)` 的厚度控制，正是
   `eq:ch05-证明-i0支集` 的内容）。 -/

/-- **Step 8（`i = 0`）的第一步：局部 Leibniz**。`ζ ∈ C_c^∞`、`u ∈ W^{k,p}(U)` 时
`ζu ∈ W^{k,p}(U)`（局部载体），其各阶弱导数为 `leib ζ (cbJet hu ·)`。 -/
theorem extMemWkpOnLoc_mul_cutoff_of_memWkp {p : ℝ≥0∞} (hp1 : 1 ≤ p) {k : ℕ}
    {U : Set (traceRn n)} {u : traceRn n → ℝ} (hu : MemWkpOn p k U u)
    {ζ : traceRn n → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ) (hζc : HasCompactSupport ζ) :
    extMemWkpOnLoc p k U (fun x => ζ x * u x) := by
  classical
  have hVmem : ∀ t : MultiIndex n, MemLp (cbJet hu t) p (volume.restrict U) := by
    intro t
    by_cases ht : t.length ≤ k
    · exact cbJet_memLp hu ht
    · rw [cbJet, dite_eq_right ht]
      exact MemLp.zero
  have hstep : ∀ (t : MultiIndex n) (i : Fin n), (i :: t).length ≤ k →
      extHasWeakDerivOn (cbJet hu t) (cbJet hu (i :: t)) U i := by
    intro t i hle
    exact extHasWeakDerivOn.of_hasWeakDeriv (cbJet_step hu t i hle)
  have hleib : ∀ is : MultiIndex n, is.length ≤ k →
      extHasWeakDerivMultiOn (fun x => ζ x * u x) is (leib ζ (fun t => cbJet hu t) is) U :=
    extHasWeakDerivMultiOn_leib_of_hasCompactSupport (U := U) (w := ζ) hζ hζc
      (p := p) hp1 (V := fun t => cbJet hu t) hVmem (k := k) hstep (u := u) (cbJet_nil hu)
  intro is his
  exact ⟨leib ζ (fun t => cbJet hu t) is, hleib is his,
    memLp_leib_of_hasCompactSupport hζ hζc hVmem is⟩

/-- **`eq:ch05-证明-i0`**：`U` 开、`u ∈ W^{k,p}(U)`、`ζ` 光滑紧支撑且
`tsupport ζ ⊆ U`。则 `ζu ∈ W^{k,p}_0(U)`。

（笔记原文对 `i = 0` 的 `ζ₀u` 写出；其中的两个性质 `spt ζ₀u ⊂⊂ U` 对应本定理的
`HasCompactSupport ζ` 与 `tsupport ζ ⊆ U`，而 `dist(spt ζ₀u, ∂U) > 0` 由
`IsCompact.exists_cthickening_subset_open` 提供。） -/
theorem memWkp0On_mul_of_tsupport_subset {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) {k : ℕ}
    {U : Set (traceRn n)} (hUo : IsOpen U) {u : traceRn n → ℝ} (hu : MemWkpOn p k U u)
    {ζ : traceRn n → ℝ} (hζ : ContDiff ℝ (↑(⊤ : ℕ∞)) ζ) (hζc : HasCompactSupport ζ)
    (hζs : tsupport ζ ⊆ U) :
    MemWkp0On p k U (fun x => ζ x * u x) := by
  classical
  set V : traceRn n → ℝ := fun x => ζ x * u x with hV
  have hloc : extMemWkpOnLoc p k U V :=
    extMemWkpOnLoc_mul_cutoff_of_memWkp hp1 hu hζ hζc
  have hc : HasCompactSupport V := hζc.mul_right
  have hsub : tsupport V ⊆ U := tsupport_mul_subset_left.trans hζs
  have hVuniv : MemWkpOn p k Set.univ V :=
    extMemWkpOnLoc.memWkpOn_of_hasCompactSupport hUo hp1 hloc hc hsub
  have hVU : MemWkpOn p k U V := MemWkpOn.mono_set (Set.subset_univ U) hVuniv
  -- `V` 局部可积
  have hLI : LocallyIntegrable V volume := by
    obtain ⟨g, hg, hmem⟩ := hVuniv [] (Nat.zero_le k)
    rw [show g = V from hg, Measure.restrict_univ] at hmem
    exact hmem.locallyIntegrable hp1
  -- 任一弱导数代表在全空间属于 `L^p`（它在 `tsupport V` 外 a.e. 为零）
  have hMem : ∀ (α : MultiIndex n), α.length ≤ k → ∀ g,
      HasWeakDerivMulti V α g → MemLp g p volume := by
    intro α hα g hg
    obtain ⟨g', hg', hg'mem⟩ := hVU α hα
    have hgg' : g =ᵐ[volume] g' := HasWeakDerivMulti.ae_eq hg hg'
    have hU : MemLp g p (volume.restrict U) :=
      MemLp.ae_eq (ae_mono Measure.restrict_le_self hgg'.symm) hg'mem
    have hz : g =ᵐ[volume.restrict (tsupport V)ᶜ] 0 :=
      HasWeakDerivMulti.ae_eq_zero_on_of_eq_zero (isClosed_tsupport V).isOpen_compl
        (fun _ hx => image_eq_zero_of_notMem_tsupport hx) hg
    have hUc : Uᶜ ⊆ (tsupport V)ᶜ := fun x hx hcon => hx (hsub hcon)
    have hzU : g =ᵐ[volume.restrict (Uᶜ)] 0 :=
      ae_mono (Measure.restrict_mono hUc le_rfl) hz
    have hzU' : ∀ᵐ x ∂volume, x ∈ Uᶜ → g x = 0 :=
      (ae_restrict_iff' hUo.measurableSet.compl).1 hzU
    have hind : MemLp (U.indicator g) p volume := by
      rw [memLp_indicator_iff_restrict hUo.measurableSet.nullMeasurableSet]
      exact hU
    refine MemLp.ae_eq ?_ hind
    filter_upwards [hzU'] with x hx
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU]
    · rw [Set.indicator_of_notMem hxU, hx hxU]
  obtain ⟨uₘ, htest, -, hconv⟩ :=
    exists_testFunction_approx_of_hasCompactSupport_subset (p := p) hp1 hp
      (k := k) (Ω := U) (W := U) hUo hUo hc hsub hsub hLI hVU hMem
  exact ⟨hVU, uₘ, htest, hconv⟩

end LeanProject.PDE
