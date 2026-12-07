# §1.2「集族」形式化状态

* 笔记：`LaTeX Project/MathNote/Measure Theory and Nonlinear Evolution Equations/contents/Chapter-01/section-02.tex`
* Lean：`MathNote/MeasureTheory/`（命名空间 `LeanProject.MeasureNotes`）
* 构建：`lake build MathNote.MeasureTheory.Chapter1`
* 检查（2026-12-06）：`lake build` 全绿；`sorry = 0`、`admit = 0`、自定义 `axiom = 0`；
  全部主声明 `#print axioms` 仅 `[propext, Classical.choice, Quot.sound]`。

> 行号说明：Lean 文件 docstring 中的行号是**改写前**的 `section-02.tex`（295 行）行号；
> 下表「现位置」是 2026-12-06 依据 Lean 证明改写后的行号。以 label 为准。

## 环境对照表

| # | 现位置 | 环境 / label | Lean 声明 | 状态 |
|---|---|---|---|---|
| 1 | 20–32 | `definition:ch01-半代数代数`（半代数、代数） | `Basic.lean`：`IsSemialgebra`、`IsAlgebra` | ✅ 逐字对应 |
| 2 | 34–58 | `theorem:jlkisjilfjifwjijw2332`（生成代数） | `S12_GeneratedAlgebra.lean`：`theorem_ch01_generatedAlgebra` | ✅ 七项结论全证；笔记原证漏「此外」四条（见下） |
| 3 | 61–102 | `example:ch01-N胞腔`（`N`-胞腔） | `S12_NCell.lean`：`proposition_ch01_NCell` | ✅ 载体改为 `Fin n → ℝ`、`I_n` 并入 ∅（见下） |
| 4 | 104–111 | `definition:ch01-sigma代数` | `Basic.lean`：`IsSigmaAlgebra` | ✅ |
| 5 | 113–115 | `definition:ch01-可测空间` | `Basic.lean`：`MeasurableSpaceData` | ✅ |
| 6 | 117–126 | `theorem:ch01-迹` | `S12_TraceMonotone.lean`：`theorem_ch01_trace` | ✅ |
| 7 | 128–133 | `definition:ch01-单调类` | `Basic.lean`：`IsMonotoneClass` | ✅ |
| 8 | 134–140 | `remark`（σ-代数是单调类；反例） | `S12_TraceMonotone.lean`：`remark_ch01_monotoneClass` | ✅ 补出「有限⇒终为常值」的论证 |
| 9 | 142–154 | `theorem`（生成 σ-代数、最小单调类） | `S12_TraceMonotone.lean`：`theorem_ch01_generatedFamilies`；`Basic.lean`：`sigmaGenOf`、`generatedMonotoneClass` | ✅ 对 `F = ∅` 的 `M₀` 加了非空条件（见下） |
| 10 | 156–158 | `definition:ch01-可分可测空间` | `Basic.lean`：`IsSeparableMeasurable` | ✅ |
| 11 | 160–165 | `proposition`（可分 ⇔ 可数代数） | `S12_GeneratedAlgebra.lean`：`proposition_ch01_separable_iff` | ✅ 补出 (⇐) 方向 |
| 12 | 167–211 | `theorem:ch01-单调类定理` | `S12_MonotoneClassTheorem.lean`：`theorem_ch01_monotoneClassTheorem` | ✅ 五步；补出非空性、有限并归纳、非增分支 |
| 13 | 216–232 | `definition:ch01-乘积sigma代数`（乘积 σ-代数、截面） | `Basic.lean`：`rectangles`、`prodSigma`、`section1`、`section2` | ✅ |
| 14 | 234–255 | `proposition:ch01-截面可测` | `S12_ProductSections.lean`：`proposition_ch01_sections` | ✅ 用无载体限制的 Ω∞，并补证笔记的 Ω = A₁×A₂ |
| 15 | 259–261 | `definition:ch01-Borel代数` | `Basic.lean`：`borelFamily` | ✅ |
| 16 | 263–276 | `proposition:ch01-GdeltaFsigma` | `S12_Borel.lean`：`proposition_ch01_GdeltaFsigma` | ✅ |
| 17 | 278–280 | `definition:ch01-Baire代数` | `Basic.lean`：`GDeltaCompact`、`baireFamily` | ✅ |
| 18 | 281–304 | `remark:ch01-实直线Borel` | `S12_Borel.lean`：`remark_ch01_realBorel` | ✅ 修正笔记 (b,∞)ᶜ 的等式（见下） |
| 19 | 306–328 | `theorem:ch01-Borel乘积` | `S12_BorelProduct.lean`：`theorem_ch01_borelProduct`、`theorem_ch01_borelProduct_real` | ✅ 「特别地」用 `Fin.appendHomeomorph` 表示类型识别 |

另新增 `remark:ch01-单调类定理`（现第 213–215 行），说明单调类定理的证明只用到「代数」
而不是「σ-代数」，修复 `section-04.tex` 第 335 行原本悬空的 `\hyperref[remark:ch01-单调类定理]`。

## 用 Lean 检查出的笔记问题

| # | 位置 | 类型 | 内容 | 处理 |
|---|---|---|---|---|
| 1 | 第 41 行 | 证明跳步 | 「此外」四条（布尔组合刻画、`F` 为代数、`F=∅`、`F` 可数）全部没有证明 | 在改写后的第 49–57 行补出完整证明 |
| 2 | 第 52、71、80 行 | 陈述为假（载体） | 第 52 行说点是 `[-∞,∞]` 的元素，但第 71 行用 `ℝ^n`、第 80 行要求 `-∞` 不属于任何胞腔；按 `[-∞,∞]^n` 读，命题为假（`(-∞,0]` 的补集含 `-∞`，但无胞腔含 `-∞`） | 按 §1.1 的区间约定取 `ℝ^n`（Lean：`Fin n → ℝ`），端点仍在 `[-∞,∞]` |
| 3 | 第 73 行 | 陈述为假（∅） | 只含 `a<b` 的胞腔族不对交封闭（两胞腔之交可为 ∅），半代数命题不成立 | `I_n` 并入 ∅；改写后的第 70 行明确定义 |
| 4 | 第 86 行 | 边界遗漏 | 差集公式 `⋃_k ⋂_l (C_k\D_l)` 在 `q=0`（`F=∅`）时内层空交为全空间，不等于 `E\F` | 改用 `A_k := C_k ∩ ⋂_l(C_k\D_l)`，`q=0` 时 `A_k:=C_k` |
| 5 | 第 122 行 | 证明跳步 | 「`M` 有限，任一单调序列终为常值」及单元素族情形未证 | 改写后的第 135–139 行补出 |
| 6 | 第 130–133 行 | 陈述为假（`F=∅`） | `M₀(∅) = ⋂{M | M 单调类, M ⊇ ∅} = ∅`（每个 `{{x}}` 都在族中），不是单调类 | 定理限定 `F ≠ ∅`，并加注（第 142–154 行） |
| 7 | 第 144 行 | 证明跳步 | 只证 (⇒)，(⇐) 未写 | 第 164 行补出 |
| 8 | 第 154–176 行 | 证明跳步 | `Ã`、`M_E`、`N_F` 未验证非空；第四步用的 `j` 元并未由第三步的二元并归纳；非增情形只写「同理」 | 第 170–211 行补出 |
| 9 | 第 255 行 | 论证有误 | `(-∞,b) = (b,∞)^c` 不成立（右端是 `(-∞,b]`） | 第 285–293 行改为 `(-∞,b) = ⋃_{q∈ℚ, q<b}(q,∞)^c` |

未发现问题：环境 1、4、5、6、7、10、13、14、15、16、17、19（环境 14 的链式包含在笔记自身
`Ω` 含载体 `E ∈ A₁×A₂` 的定义下是正确的；Lean 的 `Ω∞` 只是省去载体条件的重复检查）。
