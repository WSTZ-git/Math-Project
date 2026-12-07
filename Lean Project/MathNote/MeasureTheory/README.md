# 测度论笔记 §1.2 的 Lean 形式化

本目录把《Measure Theory and Nonlinear Evolution Equations》第一章 §1.2「集族」
（`LaTeX Project/MathNote/Measure Theory and Nonlinear Evolution Equations/contents/Chapter-01/section-02.tex`，295 行）
逐条翻译成 Lean 4 + Mathlib，并按笔记的证明步骤逐步检验。

## 约定

* 命名空间：`LeanProject.MeasureNotes`。
* 每个 LaTeX 环境（`definition` / `theorem` / `proposition` / `remark`）对应**恰好一个** Lean 声明；
  docstring 中抄录笔记原文与行号，并逐项列出假设、结论、量词的对应。
* 证明按笔记的 Step / 编号 / 分情形拆成具名 `have`，注释标出 LaTeX 行号。
* 不允许 `sorry`、`admit`、自定义 `axiom`；mathlib 缺件时在本文件内补辅助引理。
* 陈述不得加强或弱化；若笔记原文按字面为假，按最小修正形式化，并在 `ISSUES.md` 登记。

## 文件与笔记环境对照

| 文件 | 笔记环境（`section-02.tex` 改写前行号） | 内容 |
|---|---|---|
| `Ch01/Basic.lean` | 20–32、91–98、115–120、125–134、136–138、181–197、224–226、228–238、243–245 | 全部公共定义、生成族定义、基础封闭性引理 |
| `Ch01/S12_GeneratedAlgebra.lean` | 34–46；140–145 | 生成代数的存在性/最小性/布尔组合刻画；可分性等价刻画 |
| `Ch01/S12_NCell.lean` | 49–89 | `N`-胞腔族是半代数；`A₀(I_n)` = 胞腔的有限不交并 |
| `Ch01/S12_TraceMonotone.lean` | 104–113；121–123；125–134 | 迹 σ-代数；σ-代数是单调类及反例；生成族的最小性 |
| `Ch01/S12_MonotoneClassTheorem.lean` | 147–179 | 单调类定理（五步） |
| `Ch01/S12_ProductSections.lean` | 181–220 | 乘积 σ-代数、截面的可测性 |
| `Ch01/S12_Borel.lean` | 224–265 | Borel 代数、`G_δ`/`F_σ`、Baire 代数、实直线 Borel 的生成族 |
| `Ch01/S12_BorelProduct.lean` | 267–289 | 可数基拓扑空间的 Borel 乘积定理 |

> 改写后的 `section-02.tex` 行号见 `STATUS.md`；Lean docstring 中的行号是改写前原稿的行号，
> 环境与 label 一一对应不变。

## 构建

```bash
cd '/home/sk2063/Math Project/Lean Project'
lake build MathNote.MeasureTheory.Chapter1
```

单文件检查：

```bash
lake env lean MathNote/MeasureTheory/Ch01/<file>.lean
```

## 状态

见 `STATUS.md`（每完成一个环境更新一行）。
