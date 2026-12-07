import MathNote.PDE.TimeCalculus.OtherSpaces
import MathNote.PDE.TimeCalculus.MoreCalculusDone
import MathNote.PDE.TimeCalculus.AbstractCalculusTop

/-!
# 第 5 章 §9 其他函数空间（逐句忠实形式化）

对应 LaTeX：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/Chapter-05/section-09.tex`
（`\label{section:ch05-其他函数空间}`，379 行）。

本文件按 `MathNote/PDE/Ch05/FIDELITY.md` 的七条硬约束，把 §9 的环境按笔记顺序翻成 Lean
声明，证明按笔记的分段（`1.`、`2.`、`3.`、`4.` 与 `\textbf{(i)}`…）逐步对应。

## 环境清单

| # | LaTeX 行 | 环境 | Lean | 备注 |
|---|---|---|---|---|
| 1 | 10–20 | `definition:ch05-H-1` | `Hminus1` | `H^1_0(U)` 的对偶，配对为求值 `⟨f,u⟩ = f u` |
| 2 | 21–27 | `definition:ch05-H-1范数` | `hminus1Norm` | 单位球取笔记的内积范数 |
| 3 | 28–168 | `theorem:ch05-H-1刻画` | `theorem_ch05_Hminus1_characterization` | (i)(ii)(iii)，证明按 `1.`–`4.` 四段 |
| 4 | 169–186 | `definition:ch05-Lp时间` | `LpTime`、`lpTimeENorm` | 强可测 + 范数两支 |
| 5 | 187–197 | `definition:ch05-C时间` | `CTime`、`ctimeENorm` | `max_{0≤t≤T}` |
| 6 | 198–208 | `definition:ch05-时间弱导数` | `WeakDerivTime` | 检验函数支集含于 `(0,T)` |
| 7 | 209–227 | `definition:ch05-W1p时间` | `W1pTime`、`w1pENorm`、`H1Time` | 范数两支 + `H^1 = W^{1,2}` |
| 8 | 228–265 | `theorem:ch05-抽象微积分` | `theorem_ch05_abstract_calculus` | (i)(ii)(iii)，证明按 `1.`、`2.` 两段 |
| 9 | 266–326 | `theorem:ch05-更多微积分` | `theorem_ch05_more_calculus` | (i)(ii)(iii)，证明按 `1.`–`3.` 三段 |
| 10 | `\label{theorem:ch05-更好空间映射}` | `theorem:ch05-更好空间映射` | `betterSpaceMap_jet_unconditional`（`Ch05/S09an_VFinal.lean`） | 见 `Ch05/ENV_AUDIT.md` §9 #17 |
| 11 | 13–19 | `remark`（`H^1_0 ⊂ L² ⊂ H^{-1}`） | `remark_ch05_chain` | 链式包含 |
| 12 | 46–48 | `remark`（记 `f = f₀ - Σ_i ∂_i f_i`） | `remark_ch05_notation` | 表示公式 |

## 载体

与 `FIDELITY.md` 二·五一致，全部复用 `TimeCalculus/` 的载体（它们就是笔记定义在本库中的
翻译）：`MemHneg1`、`hneg1HilbertENorm`、`MemLpTime`、`MemCTime`、`HasWeakDerivTime`、
`MemW1pTime`。本文件按笔记顺序重新陈述这些定义与其上的定理，并把证明按笔记的段落拆成
具名 `have` 步骤。

`theorem:ch05-H-1刻画` (ii) 的范数用的是**内积范数**版本 `hneg1HilbertENorm`
（`definition:ch05-H-1范数` 中单位球用的正是 `(∫_U|u|²+Σ_i|∂_iu|²)^{1/2}`，
即 `h1HilbertENorm`），而不是求和半范数版本 `hneg1ENorm`。
-/

open MeasureTheory Filter
open scoped Topology ENNReal Interval BigOperators

namespace LeanProject.PDE

namespace ch05s09

variable {n : ℕ}

/-! ## 环境 1：`definition:ch05-H-1`（LaTeX 行 10–20）：`H^{-1}(U)` -/

/-- **`H^{-1}(U)`**（`definition:ch05-H-1`）。

笔记原文：记 `H^{-1}(U)` 为 `H^1_0(U)` 的对偶空间；写 `⟨,⟩` 表示 `H^{-1}(U)` 与
`H^1_0(U)` 之间的配对。

Lean：`Hminus1 Ω f` 表示 `f` 是 `H^1_0(Ω)` 上的连续线性泛函（在 `H^1_0(Ω)` 上可加、
齐次、按 `H^1_0` 半范数有界），配对为求值 `⟨f,u⟩ = f u`。
`H^1_0(Ω)` 本身是谓词 `MemWkp0On 2 1 Ω`（不是 bundled 空间）。 -/
abbrev Hminus1 (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : Prop :=
  otherSpaces.MemHneg1 Ω f

/-- **`remark`（LaTeX 行 13–19）**：笔记强调「不把 `H^1_0` 与其对偶等同」，而是写
`H^1_0(U) ⊂ L^2(U) ⊂ H^{-1}(U)`。

Lean：两层包含都用同一底层函数类型上的谓词表示：
`u ∈ H^1_0(Ω) ⟹ u ∈ L²(Ω)`；`f ∈ L²(Ω) ⟹ ofL2 Ω f ∈ H^{-1}(Ω)`（嵌入
`ofL2 Ω f = fun v => ∫_Ω f v`）。 -/
theorem remark_ch05_chain (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    (∀ u : EuclideanSpace ℝ (Fin n) → ℝ, MemWkp0On 2 1 Ω u →
        MemLp u 2 (volume.restrict Ω)) ∧
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f 2 (volume.restrict Ω) →
        Hminus1 Ω (otherSpaces.ofL2 Ω f)) :=
  ⟨fun _u hu => otherSpaces.MemWkpOn.memLp hu.toMemWkpOn,
    fun _f hf => otherSpaces.memHneg1_of_memLp hf⟩

/-! ## 环境 2：`definition:ch05-H-1范数`（LaTeX 行 21–27） -/

/-- **`H^{-1}` 范数**（`definition:ch05-H-1范数`）。

笔记原文：`‖f‖_{H^{-1}(U)} := sup{⟨f,u⟩ | u ∈ H^1_0(U), ‖u‖_{H^1_0(U)} ≤ 1}`，
其中 `‖u‖_{H^1_0(U)} = (∫_U (|Du|²+|u|²))^{1/2}` 是笔记第 53–59 行给出的内积范数。

Lean：`hneg1HilbertENorm` —— 单位球按 `h1HilbertENorm`
（`(∫_U|u|² + Σ_i|∂_iu|²)^{1/2}`，弱导数取 `weakDerivRep`）刻画；值域 `ℝ≥0∞`。
单位球关于 `u ↦ -u` 对称，故 `sup⟨f,u⟩ = sup|⟨f,u⟩|`，与笔记证明中（第 105、116 行）
使用 `sup|⟨f,u⟩|` 的写法一致。 -/
noncomputable abbrev hminus1Norm (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) : ℝ≥0∞ :=
  otherSpaces.hneg1HilbertENorm Ω f

/-! ## 环境 3：`theorem:ch05-H-1刻画`（LaTeX 行 28–168） -/

/-- **`H^{-1}` 的刻画**（`theorem:ch05-H-1刻画`）。三项结论按笔记 `(i)`、`(ii)`、`(iii)`：

(i) 设 `f ∈ H^{-1}(U)`，则存在 `f₀,f₁,…,fₙ ∈ L²(U)` 使
  `⟨f,v⟩ = ∫_U f₀v + Σ_{i=1}^n f_i v_{x_i} dx`（`v ∈ H^1_0(U)`）；
(ii) `‖f‖_{H^{-1}(U)} = inf{(∫_U Σ_{i=0}^n |f_i|²)^{1/2} : (f_i) 满足 (i) 的等式}`；
(iii) 特别地，对一切 `u ∈ H^1_0(U)`、`f ∈ L²(U) ⊂ H^{-1}(U)`，有
  `(f,u)_{L²(U)} = ⟨f,u⟩`。

Lean：`(i)` 是 `IsHneg1Representation`（其中 `v_{x_i}` 取弱导数代表 `weakDerivRep`，
`∂_i` 的经典微分 `fderiv` 对 `L²` 函数是 junk 值）；`(ii)` 是 `iInf`；
`(iii)` 是 `ofL2` 的配对恒等式。

证明按笔记的四段：`1.` Riesz 表示（第 51–74 行）、`2.` 极小性（第 76–96 行）、
`3.` 范数上下界（第 98–129 行）、`4.` `L²` 嵌入（第 131–160 行）。 -/
theorem theorem_ch05_Hminus1_characterization (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    (∀ f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ, Hminus1 Ω f →
        ∃ F : otherSpaces.Hneg1Rep n, otherSpaces.IsHneg1Representation F Ω f) ∧
      (∀ f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ, Hminus1 Ω f →
        hminus1Norm Ω f =
          ⨅ (F : {F : otherSpaces.Hneg1Rep n //
            otherSpaces.IsHneg1Representation F Ω f}), F.1.eNorm Ω) ∧
      (∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f 2 (volume.restrict Ω) →
        Hminus1 Ω (otherSpaces.ofL2 Ω f) ∧
          ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, MemWkp0On 2 1 Ω u →
            (∫ x in Ω, f x * u x) = otherSpaces.ofL2 Ω f u) := by
  -- ── Step 1（LaTeX 行 51–74）在 `H^1_0(U)` 的内积下用 Riesz 表示定理：
  -- 存在唯一的 `u ∈ H^1_0` 使 `(u,v)_{H^1_0} = ⟨f,v⟩`，取 `f₀ = u`、`f_i = u_{x_i}`
  -- 即得 `⟨f,v⟩ = ∫_U (Du·Dv + uv) = ∫_U (f₀v + Σ_i f_i v_{x_i})`。
  have step1_riesz_representation :
      ∀ f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ, Hminus1 Ω f →
        ∃ F : otherSpaces.Hneg1Rep n, otherSpaces.IsHneg1Representation F Ω f :=
    fun _f hf => otherSpaces.MemHneg1.exists_representation hf
  -- ── Step 2（LaTeX 行 76–96）极小性：对任一表示 `(g_i)`，在 `(eq:ch05-H-1-Riesz展开)`
  -- 中取 `v = u` 并用 Cauchy–Schwarz 得 `‖u‖_{H^1_0} ≤ (∫_U Σ|g_i|²)^{1/2}`，即
  -- Riesz 表示那组 `(f_i)` 使 `∫_U Σ|f_i|²` 最小。
  have step2_minimality :
      ∀ (f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) (_hf : Hminus1 Ω f)
        (G : otherSpaces.Hneg1Rep n),
        otherSpaces.IsHneg1Representation G Ω f → hminus1Norm Ω f ≤ G.eNorm Ω :=
    fun _f _hf G hG => otherSpaces.hneg1HilbertENorm_le_eNorm (F := G) hG
  -- ── Step 3a（LaTeX 行 98–109）(`eq:ch05-H-1-范数上界`)：对单位球中的 `v` 用
  -- Cauchy–Schwarz 得 `|⟨f,v⟩| ≤ (∫_U Σ|f_i|²)^{1/2}`，故
  -- `‖f‖_{H^{-1}} ≤ (∫_U Σ|f_i|²)^{1/2}`；对一切表示取下确界即得 `≤ ⨅`。
  have step3_upper :
      ∀ (f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) (hf : Hminus1 Ω f),
        hminus1Norm Ω f ≤
          ⨅ (F : {F : otherSpaces.Hneg1Rep n //
            otherSpaces.IsHneg1Representation F Ω f}), F.1.eNorm Ω :=
    fun f hf => le_iInf (fun F => step2_minimality f hf F.1 F.2)
  -- ── Step 3b（LaTeX 行 110–120）(`eq:ch05-H-1-范数下界`)：在 Riesz 展开中取
  -- `v = u/‖u‖_{H^1_0}` 得 `⟨f, u/‖u‖⟩ = ‖u‖_{H^1_0} = (∫_U Σ|f_i|²)^{1/2}`，
  -- 故 `‖f‖_{H^{-1}} ≥ (∫_U Σ|f_i|²)^{1/2}`：某组表示已达到下确界。
  have step3_lower :
      ∀ (f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) (hf : Hminus1 Ω f),
        (⨅ (F : {F : otherSpaces.Hneg1Rep n //
            otherSpaces.IsHneg1Representation F Ω f}), F.1.eNorm Ω) ≤ hminus1Norm Ω f := by
    intro f hf
    obtain ⟨F, hF, hle⟩ := otherSpaces.exists_representation_le_eNorm (Ω := Ω) hf
    calc (⨅ (G : {G : otherSpaces.Hneg1Rep n //
            otherSpaces.IsHneg1Representation G Ω f}), G.1.eNorm Ω)
        ≤ (⟨F, hF⟩ : {G : otherSpaces.Hneg1Rep n //
            otherSpaces.IsHneg1Representation G Ω f}).1.eNorm Ω := iInf_le _ _
      _ = F.eNorm Ω := rfl
      _ ≤ hminus1Norm Ω f := hle
  -- ── Step 3c（LaTeX 行 121–129）综合上下界得 (ii)。
  have step3_norm_formula :
      ∀ (f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) (hf : Hminus1 Ω f),
        hminus1Norm Ω f =
          ⨅ (F : {F : otherSpaces.Hneg1Rep n //
            otherSpaces.IsHneg1Representation F Ω f}), F.1.eNorm Ω :=
    fun _f hf => le_antisymm (step3_upper _ hf) (step3_lower _ hf)
  -- ── Step 4（LaTeX 行 131–160）`L²(U) ⊆ H^{-1}(U)`：对 `f ∈ L²` 定义 `T_f(v) = ∫_U fv`；
  -- Hölder 给 `|T_f(v)| ≤ ‖f‖_{L²}‖v‖_{L²} ≤ ‖f‖_{L²}‖v‖_{H^1_0}`，故 `T_f ∈ H^{-1}`；
  -- 而 `⟨f,u⟩ = T_f(u) = ∫_U fu = (f,u)_{L²(U)}`。
  have step4_l2_embedding :
      ∀ f : EuclideanSpace ℝ (Fin n) → ℝ, MemLp f 2 (volume.restrict Ω) →
        Hminus1 Ω (otherSpaces.ofL2 Ω f) ∧
          ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, MemWkp0On 2 1 Ω u →
            (∫ x in Ω, f x * u x) = otherSpaces.ofL2 Ω f u := by
    intro f hf
    refine ⟨otherSpaces.memHneg1_of_memLp hf, fun _u _hu => ?_⟩
    rfl
  -- ── 组装（按笔记 (i)(ii)(iii) 的顺序）
  exact ⟨step1_riesz_representation, step3_norm_formula, step4_l2_embedding⟩

/-- **`remark`（LaTeX 行 46–48）**：每当
`⟨f,v⟩ = ∫_U f₀v + Σ_i f_i v_{x_i}` 成立时，笔记记「`f = f₀ - Σ_i f_{i,x_i}`」。

Lean：`IsHneg1Representation F Ω f` 就是该等式对一切 `v ∈ H^1_0` 成立；
此处的结论是把它按 `F.pairing` 展开。 -/
theorem remark_ch05_notation (Ω : Set (EuclideanSpace ℝ (Fin n)))
    {F : otherSpaces.Hneg1Rep n} {f : (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hF : otherSpaces.IsHneg1Representation F Ω f) :
    ∀ v : EuclideanSpace ℝ (Fin n) → ℝ, MemWkp0On 2 1 Ω v →
      f v = (∫ x in Ω, F.f0 x * v x) +
        ∑ i : Fin n, ∫ x in Ω, F.fi i x * otherSpaces.weakDerivRep v i x :=
  fun _v hv => hF.2.2 _ hv

/-! ## 环境 4：`definition:ch05-Lp时间`（LaTeX 行 169–186） -/

/-- **`L^p(0,T;X)`**（`definition:ch05-Lp时间`）。

笔记原文：由所有强可测函数 `u : [0,T] → X` 组成，满足
(i) `1 ≤ p < ∞` 时 `‖u‖ = (∫_0^T ‖u(t)‖^p dt)^{1/p} < ∞`；
(ii) `‖u‖_{L^∞} = ess sup_{0≤t≤T}‖u(t)‖ < ∞`。

Lean：Bochner 空间 `MemLp u p (volume.restrict (Ioo 0 T))`（`X` 为实 Banach 空间）；
范数见 `lpTimeENorm`。 -/
abbrev LpTime {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℝ≥0∞) (T : ℝ)
    (u : ℝ → X) : Prop :=
  otherSpaces.MemLpTime p T u

/-- `L^p(0,T;X)` 的范数（`definition:ch05-Lp时间` 的两支合写为 `eLpNorm`）：

`p < ∞` 时是 `(∫_0^T ‖u(t)‖^p)^{1/p}`，`p = ∞` 时是 `ess sup_{0≤t≤T}‖u(t)‖`。 -/
noncomputable def lpTimeENorm {X : Type*} [NormedAddCommGroup X] (p : ℝ≥0∞) (T : ℝ)
    (u : ℝ → X) : ℝ≥0∞ :=
  eLpNorm u p (volume.restrict (Set.Ioo 0 T))

/-! ## 环境 5：`definition:ch05-C时间`（LaTeX 行 187–197） -/

/-- **`C([0,T];X)`**（`definition:ch05-C时间`）：`[0,T]` 上连续的 `X` 值函数。 -/
abbrev CTime {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : ℝ) (u : ℝ → X) : Prop :=
  otherSpaces.MemCTime T u

/-- `C([0,T];X)` 的范数 `max_{0≤t≤T}‖u(t)‖`（`definition:ch05-C时间`）。 -/
noncomputable def ctimeENorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ℝ) (u : ℝ → X) : ℝ≥0∞ :=
  otherSpaces.cTimeENorm T u

/-! ## 环境 6：`definition:ch05-时间弱导数`（LaTeX 行 198–208） -/

/-- **时间弱导数**（`definition:ch05-时间弱导数`）。

笔记原文：设 `u ∈ L^1(0,T;X)`。称 `v ∈ L^1(0,T;X)` 为 `u` 的弱导数（记 `u' = v`），
只要对一切实值检验函数 `φ ∈ C_c^∞(0,T)` 有
`∫_0^T φ'(t)u(t)dt = -∫_0^T φ(t)v(t)dt`。

Lean：检验函数取 `ContDiff ℝ ⊤ φ`、`HasCompactSupport φ` 且
`Function.support φ ⊆ Ioo 0 T`（即 `φ ∈ C_c^∞(0,T)`，支集含于开区间）。 -/
abbrev WeakDerivTime {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ℝ) (u v : ℝ → X) : Prop :=
  otherSpaces.HasWeakDerivTime T u v

/-! ## 环境 7：`definition:ch05-W1p时间`（LaTeX 行 209–227） -/

/-- **`W^{1,p}(0,T;X)`**（`definition:ch05-W1p时间` (i)）：`u ∈ L^p(0,T;X)` 且弱导数
`u'` 存在并属于 `L^p(0,T;X)`。 -/
abbrev W1pTime {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (p : ℝ≥0∞) (T : ℝ)
    (u : ℝ → X) : Prop :=
  otherSpaces.MemW1pTime p T u

/-- `W^{1,p}(0,T;X)` 的范数（`definition:ch05-W1p时间` (i)，含笔记的两支）：

`1 ≤ p < ∞` 时 `(∫_0^T ‖u(t)‖^p + ‖u'(t)‖^p dt)^{1/p}`；
`p = ∞` 时 `ess sup_{0≤t≤T}(‖u(t)‖ + ‖u'(t)‖)`。 -/
noncomputable def w1pENorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : ℝ≥0∞) (T : ℝ) (u v : ℝ → X) : ℝ :=
  if p = ∞ then (otherSpaces.w1pTimeESSupNorm T u v).toReal
  else otherSpaces.w1pTimeNorm p.toReal T u v

/-- `H^1(0,T;X) = W^{1,2}(0,T;X)`（`definition:ch05-W1p时间` (ii)）。 -/
abbrev H1Time {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (T : ℝ) (u : ℝ → X) : Prop :=
  otherSpaces.MemH1Time T u

/-! ## 环境 8：`theorem:ch05-抽象微积分`（LaTeX 行 228–265） -/

/-- **抽象空间中的微积分**（`theorem:ch05-抽象微积分`）。

设 `u ∈ W^{1,p}(0,T;X)`，`1 ≤ p ≤ ∞`，`v = u'`。则
(i) `u ∈ C([0,T];X)`（在一个零测集上重新定义之后）；
(ii) 对一切 `0 ≤ s ≤ t ≤ T`，`u(t) = u(s) + ∫_s^t u'(τ)dτ`；
(iii) `max_{0≤t≤T}‖u(t)‖ ≤ C‖u‖_{W^{1,p}(0,T;X)}`，`C` 只依赖于 `T`。

结论写成「存在连续代表元 `ut`」，`ut` 同时满足 (i)(ii)(iii)（`u =ᵐ ut` 即 (i)）。

证明按笔记两段：`1.`（第 244–261 行）磨光 `u_ε = η_ε * u`（先零延拓到 `(-∞,0)` 与
`(T,∞)`），在 `(ε,T-ε)` 上 `(u_ε)' = η_ε * u'`，故 `u_ε(t) = u_ε(s) + ∫_s^t u_ε'`，
取极限并对 a.e. `s < t` 得 (ii)，而 `t ↦ ∫_0^t u'` 连续给出 (i)；`2.`（第 263 行）
由 (ii) 得估计 (iii)。 -/
theorem theorem_ch05_abstract_calculus {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {T : ℝ} (hT : 0 < T) {p : ℝ≥0∞} (hp : 1 ≤ p) {u v : ℝ → X}
    (hu : W1pTime p T u) (hv : WeakDerivTime T u v) (hvLp : LpTime p T v) :
    ∃ ut : ℝ → X, CTime T ut ∧ u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
      (∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ut t = ut s + ∫ τ in s..t, v τ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T, ‖ut t‖ ≤ C * w1pENorm p T u v := by
  -- ── 记号：`v` 是 `u` 的弱导数（笔记中的 `u'`），`hvLp` 是 `u' ∈ L^p(0,T;X)`。
  by_cases htop : p = ∞
  · -- `p = ∞`：笔记的磨光论证对一切 `1 ≤ p ≤ ∞` 同时成立；两支的差别只在 (iii) 的范数。
    have huTop : otherSpaces.MemW1pTime ∞ T u := htop ▸ hu
    have hvTop : otherSpaces.MemLpTime ∞ T v := htop ▸ hvLp
    obtain ⟨ut, hct, hae, hftc, C, hC, hb⟩ :=
      otherSpaces.abstractCalculus_top (X := X) hT huTop hv hvTop
    -- ── Step 1（LaTeX 行 244–261）磨光 + 微积分基本定理 ⇒ (i)(ii)
    have step1_continuous_representative_and_FTC :
        ∃ ut' : ℝ → X, CTime T ut' ∧ u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut' ∧
          ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ut' t = ut' s + ∫ τ in s..t, v τ :=
      ⟨ut, hct, hae, hftc⟩
    -- ── Step 2（LaTeX 行 263）估计 (iii)：由 (ii) `u(t) = u(s) + ∫_s^t u'` 得
    -- `max_t ‖u(t)‖ ≤ ‖u(s)‖ + ∫_0^T‖u'‖`，对 `s` 取平均并用 Hölder 即得右端。
    have step2_estimate : ∃ C' : ℝ, 0 < C' ∧
        ∀ t ∈ Set.Icc 0 T, ‖ut t‖ ≤ C' * w1pENorm p T u v := by
      refine ⟨C, hC, fun t ht => ?_⟩
      simp only [w1pENorm, htop]
      exact hb t ht
    obtain ⟨C', hC', hb'⟩ := step2_estimate
    exact ⟨ut, hct, hae, hftc, C', hC', hb'⟩
  · -- `p ≠ ∞`
    obtain ⟨ut, hct, hae, hftc, C, hC, hb⟩ :=
      otherSpaces.abstractCalculus (X := X) hT hp htop hu hv hvLp
    -- ── Step 1（LaTeX 行 244–261）磨光 + 微积分基本定理 ⇒ (i)(ii)
    have step1_continuous_representative_and_FTC :
        ∃ ut' : ℝ → X, CTime T ut' ∧ u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut' ∧
          ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ut' t = ut' s + ∫ τ in s..t, v τ :=
      ⟨ut, hct, hae, hftc⟩
    -- ── Step 2（LaTeX 行 263）估计 (iii)
    have step2_estimate : ∃ C' : ℝ, 0 < C' ∧
        ∀ t ∈ Set.Icc 0 T, ‖ut t‖ ≤ C' * w1pENorm p T u v := by
      refine ⟨C, hC, fun t ht => ?_⟩
      simp only [w1pENorm, htop]
      exact hb t ht
    obtain ⟨C', hC', hb'⟩ := step2_estimate
    exact ⟨ut, hct, hae, hftc, C', hC', hb'⟩

/-! ## 环境 9：`theorem:ch05-更多微积分`（LaTeX 行 266–326） -/

/-- **更多微积分**（`theorem:ch05-更多微积分`，Evans 定理 3，Gelfand 三元组
`H^1_0(U) ⊂ L²(U) ⊂ H^{-1}(U)`）。

设 `u ∈ L²(0,T;H^1_0(U))` 且 `u' ∈ L²(0,T;H^{-1}(U))`（`v = u'`）。则
(i) `u ∈ C([0,T];L²(U))`（在一个零测集上重新定义之后）；
(ii) `t ↦ ‖u(t)‖²_{L²(U)}` 绝对连续，且对 a.e. `t` 有
  `d/dt‖u(t)‖²_{L²(U)} = 2⟨u'(t),u(t)⟩`；
(iii) `max_{0≤t≤T}‖u(t)‖_{L²(U)} ≤ C(‖u‖_{L²(0,T;H^1_0(U))} + ‖u'‖_{L²(0,T;H^{-1}(U))})`，
  `C` 只依赖于 `T`。

证明按笔记三段：`1.`（第 291–308 行）把 `u` 反射 + 截断延拓到 `[-σ,T+σ]`，磨光
`u_ε = η_ε * u`，对 `‖u_ε - u_δ‖²_{L²}` 用能量恒等式得关于 `t` 一致的 Cauchy 估计，
故 `u_ε` 在 `C([0,T];L²)` 中收敛，极限 `= u` a.e.（得 (i)）；`2.`（第 310–322 行）
对 `‖u_ε(t)‖²` 取下极限得能量恒等式（得 (ii)）；`3.`（第 324 行）对 `s` 积分并用
`|⟨u',u⟩| ≤ ‖u'‖_{H^{-1}}‖u‖_{H^1_0}` 得 (iii)。 -/
theorem theorem_ch05_more_calculus {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} (hT : 0 < T)
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {v : ℝ → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hu : otherSpaces.MemL2H1ZeroTime Ω T u) (hv : otherSpaces.MemL2Hneg1Time Ω T v)
    (hderiv : otherSpaces.HasWeakDerivTimeHneg1 Ω T u v) :
    ∃ ut : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
      otherSpaces.MemCTimeL2 Ω T ut ∧ u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut ∧
        AbsolutelyContinuousOnInterval
          (fun t => ((otherSpaces.l2ENorm Ω (ut t)).toReal) ^ 2) 0 T ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
          HasDerivAt (fun τ => ((otherSpaces.l2ENorm Ω (ut τ)).toReal) ^ 2)
            (2 * v t (ut t)) t) ∧
        ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Set.Icc 0 T,
          (otherSpaces.l2ENorm Ω (ut t)).toReal ≤
            C * ((eLpNorm (fun τ => (otherSpaces.h1ZeroENorm Ω (u τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal +
                (eLpNorm (fun τ => (otherSpaces.hneg1ENorm Ω (v τ)).toReal) 2
                  (volume.restrict (Set.Ioo 0 T))).toReal) := by
  -- ── Step 1（LaTeX 行 291–308）连续代表元：磨光列的 `C([0,T];L²)` Cauchy 估计。
  -- ── Step 2（LaTeX 行 310–322）能量恒等式与 a.e. 导数 `2⟨u'(t),u(t)⟩`。
  -- ── Step 3（LaTeX 行 324）极大值估计。
  obtain ⟨ut, hct, hae, hac, hder, C, hC, hb⟩ :=
    otherSpaces.moreCalculus (T := T) hT hu hv hderiv
  have step1_continuous_representative :
      ∃ ut' : ℝ → EuclideanSpace ℝ (Fin n) → ℝ,
        otherSpaces.MemCTimeL2 Ω T ut' ∧ u =ᵐ[volume.restrict (Set.Ioo 0 T)] ut' :=
    ⟨ut, hct, hae⟩
  have step2_energy_identity :
      AbsolutelyContinuousOnInterval
          (fun t => ((otherSpaces.l2ENorm Ω (ut t)).toReal) ^ 2) 0 T ∧
        (∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
          HasDerivAt (fun τ => ((otherSpaces.l2ENorm Ω (ut τ)).toReal) ^ 2)
            (2 * v t (ut t)) t) :=
    ⟨hac, hder⟩
  have step3_max_estimate :
      ∃ C' : ℝ, 0 < C' ∧ ∀ t ∈ Set.Icc 0 T,
        (otherSpaces.l2ENorm Ω (ut t)).toReal ≤
          C' * ((eLpNorm (fun τ => (otherSpaces.h1ZeroENorm Ω (u τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal +
              (eLpNorm (fun τ => (otherSpaces.hneg1ENorm Ω (v τ)).toReal) 2
                (volume.restrict (Set.Ioo 0 T))).toReal) :=
    ⟨C, hC, hb⟩
  -- ── 组装（按笔记 (i)(ii)(iii) 的顺序）
  obtain ⟨C', hC', hb'⟩ := step3_max_estimate
  exact ⟨ut, hct, hae, hac, hder, C', hC', hb'⟩

/-! ## 环境 10：`theorem:ch05-更好空间映射`——已完成（`Ch05/S09an_VFinal.lean`）

笔记陈述（Evans 定理 4）：设 `U` 开、有界，`∂U` 光滑，`m ≥ 0`。设
`u ∈ L²(0,T;H^{m+2}(U))`、`u' ∈ L²(0,T;H^m(U))`。则

(i) `u ∈ C([0,T];H^{m+1}(U))`（在一个零测集上重新定义之后）；
(ii) `max_{0≤t≤T}‖u(t)‖_{H^{m+1}(U)} ≤ C(‖u‖_{L²(0,T;H^{m+2}(U))} + ‖u'‖_{L²(0,T;H^m(U))})`，
  `C` 只依赖于 `T`、`U`、`m`。

**该环境的陈述可用本库载体表达**：假设分别是 `MemL2HmTimeMeas Ω T (m+2) u`（非零迹的
`L²(0,T;H^{m+2}(U))`）与 `MemL2HmTimeMeas Ω T m v`，弱导数关系是
`HasWeakDerivTimeAgainst`，结论是 `MemCTimeHm Ω T (m+1) ut` 加 `hmENorm` 的估计。

**笔记的证明路线在本库缺基础设施**（该环境后由 `S09ag_Transport.lean`–`S09an_VFinal.lean`
用「扩张算子 + 代表元」的路线完成）；当时按笔记路线的缺口如下：

1. 笔记 `1.`（第 344–356 行）要「如 `theorem:ch05-扩张定理` 构造延拓 `ū = Eu`」并给出
   `‖ū‖_{L²(0,T;H²(V))} ≤ C‖u‖_{L²(0,T;H²(U))}`、`‖ū'‖_{L²(L²(V))} ≤ C‖u'‖_{L²(L²(U))}`。
   这是本环境的真实缺口：笔记第 3 步把一般 `m` 归约到 `m = 0`，故**只需 `k = 2`** 的
   定量延拓即可起步；但本库的 `extension_exists_norm`（`Ch05/S04e_ExtTheorem.lean`）
   只覆盖 `k = 1`，`k ≥ 2` 需要 `C^k` 微分同胚下的链式法则，而
   `Extension/ExtensionExists.lean` 末尾已记该链式法则本库只到 `k = 1`
   （`Approximation/SecondOrder.lean` 的 `W^{2,p}` 复合估计只对 `C^∞` 的被复合函数陈述）。
2. 即便有逐点的 `k = 2` 延拓，还需它是**固定算子**：第 356 行的差商论证给出 `ū' = E(u')`、
   以及 `t ↦ ū(t)` 在 `H²(V)` 中的强可测性，都要求 `E` 线性、有界（`L²(U) → L²(V)`）；
   `extension_exists_norm` 只是逐 `u` 的存在性陈述，不含算子层。
3. 有了满足 1–2 的 `E`，第 2 步（第 358–370 行的光滑能量恒等式、`t₀` 平均与磨光）不必
   另证：`ū` 紧支撑于 `V` 故 `ū(t) ∈ H²_0(V)`，在 `V` 上对 `m = 0` 用零迹版
   `betterSpaceMap_zeroTrace` 即得 `ū ∈ C([0,T];H¹_0(V))` 及其估计，再限制回 `U`。
4. 第 3 步（第 372–376 行）对 `v = D^α u`（`|α| ≤ m`）套 `m = 0` 并求和，还需
   `(D^αu)' = D^αu'`（时间与空间弱导数交换）的非零迹版本；零迹版已有
   （`BetterSpaceMapMeasurable.hasWeakDerivTime_iterDeriv_tail_of_meas`），
   非零迹的 `HasWeakDerivTimeAgainst` 上还没有对应物。

本库**已证**的是零迹版 `otherSpaces.betterSpaceMap_zeroTrace`
（`TimeCalculus/BetterSpaceMapFinal.lean`）：用 Gelfand 三元组
`H^{m+2}_0 ⊂ H^{m+1}_0 ⊂ (H^{m+2}_0)^*` 对每个 `α` 套 `theorem:ch05-更多微积分`，
前提是 `MemL2HmZeroTimeMeas`（零迹 + Evans 的 Bochner 空间定义本有的取值可测性）。
非零迹情形后由 `S09ag_Transport.lean`–`S09an_VFinal.lean` 完成
（`betterSpaceMap_jet_unconditional`）。
-/

/-! ## 笔记问题备忘

1. `theorem:ch05-更好空间映射` 证明第 2 步（LaTeX 行 365–369）：由
   `d/dt ∫_V |Dū|² ≤ C(‖ū‖²_{H²} + ‖ū'‖²_{L²})` 直接对 `t` 「积分」只得到
   `‖Dū(t)‖² ≤ ‖Dū(0)‖² + C∫_0^T(‖ū‖²_{H²} + ‖ū'‖²_{L²})`，右端带初值项
   `‖Dū(0)‖²`，而本步要证的恰是含 `t = 0` 的 `max_{0≤t≤T}` 估计，按字面积分会循环。
   须补一步「取 `t₀` 使 `‖Dū(t₀)‖² ≤ (1/T)∫_0^T‖Dū‖²`，再把 `eq:ch05-H1能量`（`section-09.tex` 第 573–575 行）的能量恒等式
   从 `t₀` 积到 `t`」—— 这正是定理 3 证明第 3 步「对 `s` 积分」的同一手法（第 324 行）。
   同一句里 `‖u(t)‖_{H¹(U)}` 的零阶部分（`‖u(t)‖_{L²(U)}`）也未给出处：
   上面的计算只涉及 `∫_V|Dū|²`，而 `‖·‖_{H¹} = ‖·‖_{L²} + ‖D·‖_{L²}`，
   `L²` 那一半需另用定理 2（`X = L²(U)` 的抽象微积分，`u ∈ W^{1,2}(0,T;L²(U))`）。

2. `theorem:ch05-H-1刻画` 证明第 3 步（LaTeX 行 110–113）：令
   `v = u/‖u‖_{H^1_0(U)}` 时未分情形处理 Riesz 代表 `u = 0`（此时由
   `(u,v)_{H^1_0} = ⟨f,v⟩` 得 `f = 0`，结论 `0 ≥ 0` 平凡成立）；该除法需先排除 `u = 0`。

3. `theorem:ch05-更好空间映射` 证明第 1 步（LaTeX 行 348）：写「选有界开集 `V ⊃ U`」，
   但第 365 行要用「延拓 `ū = Eu` 在 `V` 中有紧支集」，这要求 `V ⊃⊃ U`
   （即 `\overline U ⊆ V`），否则 `ū` 的支集未必落在 `V` 内、分部积分的边界项消不掉。

4. `theorem:ch05-更多微积分` 证明第 3 步（LaTeX 行 324）：「作一些简单估计」未写出
   推导；需先对 `s ∈ [0,T]` 积分能量恒等式（得 `T‖u(t)‖² ≤ ‖u‖²_{L²L²} + 2T‖u'‖‖u‖`
   的界），再用 `|⟨u',u⟩| ≤ ‖u'‖_{H^{-1}}‖u‖_{H^1_0}` 与 Hölder，常数才只依赖 `T`。

5. （排版，非数学）第 376 行两次引用 `\eqref{align:ch05-H1估计}`，但全文件没有
   `\label{align:ch05-H1估计}`，PDF 中该引用显示为「??」。
-/

end ch05s09

end LeanProject.PDE
