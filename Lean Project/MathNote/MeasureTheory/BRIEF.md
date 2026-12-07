# 子任务通用要求（§1.2 Lean 形式化）

你在 WSL 中的 Lean 工程里工作。工程根目录：

```
/home/sk2063/Math Project/Lean Project
```

笔记原文（WSL 路径）：

```
/home/sk2063/Math Project/LaTeX Project/MathNote/Measure Theory and Nonlinear Evolution Equations/contents/Chapter-01/section-02.tex
```

公共定义文件：`MathNote/MeasureTheory/Ch01/Basic.lean`（已编译成 olean，可直接 import）。
命名空间：`LeanProject.MeasureNotes`。

## 硬性要求

1. **一个 LaTeX 环境对应恰好一个 Lean 声明**。声明名用 `theorem_<label>` / `proposition_<label>` /
   `definition_<label>` 风格（label 取自笔记的 `\label{}`，去掉 `:` 与非法字符）。
2. 声明的 docstring 必须包含：
   - `LaTeX: <label>（section-02.tex 第 A–B 行）`；
   - 笔记原文（逐字抄录，公式可用 Lean 记号重写）；
   - `假设对应：` 逐项列出笔记假设与 Lean 参数的对应；
   - `结论对应：` 逐项列出；
   - 量词顺序与常数依赖的说明。
3. 证明必须按笔记的步骤组织：每个 `\textbf{Step}` / 编号条目 / 分情形分支对应一个有名字的
   `have`（或一个独立的辅助 `lemma`），并写注释 `-- LaTeX 第 A–B 行：<该步要点>`。
   不允许用一个大的 `by` 块吞掉多个步骤。
4. **不允许 `sorry`、`admit`、自定义 `axiom`、`True` 空壳**；不允许加强假设或弱化结论。
5. 只创建/修改分配给你的那一个文件。**不要修改 `Basic.lean` 或别人的文件，不要运行 `lake build`**。
   缺通用引理时，在你自己的文件里补 `private` 或带前缀的辅助引理。
6. 编译检查（必须实际运行）：

```
cd '/home/sk2063/Math Project/Lean Project'
lake env lean MathNote/MeasureTheory/Ch01/<你的文件>.lean
```

   零 error 才算完成（warning 可以接受）。若某处走不通，先判断是 Lean 编码问题还是笔记问题；
   笔记问题按最小修正继续做，并在报告里登记。

## 工程注意事项

* 本工具链中 `Set α` 是 **structure**（不是 `α → Prop` 的 abbrev）。因此：
  - `m.MeasurableSet'` 的类型是 `Set X → Prop`，不能直接当作 `Set (Set X)`；
  - 要用 `{s : Set X | m.MeasurableSet' s}`；
  - `MeasurableSet[m] s` 记号需要 `open scoped MeasureTheory`。
* `import Mathlib` 即可；文件开头写 `import MathNote.MeasureTheory.Ch01.Basic`（不要再 `import Mathlib`）。
* 文件末尾 `end LeanProject.MeasureNotes`。
* 需要查 mathlib 引理时：

```
cd '/home/sk2063/Math Project/Lean Project/.lake/packages/mathlib'
grep -rn '关键字' Mathlib/MeasureTheory Mathlib/Topology | head
```

## 公共 API（`Basic.lean`，已在命名空间内）

```lean
def IsSemialgebra (S : Set (Set X)) : Prop
def IsAlgebra (A : Set (Set X)) : Prop
def IsSigmaAlgebra (A : Set (Set X)) : Prop
def IsMonotoneClass (M : Set (Set X)) : Prop
def generatedAlgebra (F : Set (Set X)) : Set (Set X)
def sigmaGenOf (F : Set (Set X)) : Set (Set X)
def generatedMonotoneClass (F : Set (Set X)) : Set (Set X)
def IsSeparableMeasurable (A : Set (Set X)) : Prop
def rectangles (A₁ : Set (Set X)) (A₂ : Set (Set Y)) : Set (Set (X × Y))
def prodSigma (A₁) (A₂) : Set (Set (X × Y))
def section1 (E : Set (X × Y)) (x : X) : Set Y
def section2 (E : Set (X × Y)) (y : Y) : Set X
def borelFamily [TopologicalSpace X] : Set (Set X)
def GDelta [TopologicalSpace X] : Set (Set X)
def FSigma [TopologicalSpace X] : Set (Set X)
def GDeltaCompact [TopologicalSpace X] : Set (Set X)
def baireFamily [TopologicalSpace X] : Set (Set X)

theorem isAlgebra_sInter / isSigmaAlgebra_sInter / isMonotoneClass_sInter
theorem subset_generatedAlgebra / generatedAlgebra_isAlgebra / generatedAlgebra_minimal
theorem subset_sigmaGenOf / sigmaGenOf_isSigmaAlgebra / sigmaGenOf_minimal
theorem subset_generatedMonotoneClass / generatedMonotoneClass_isMonotoneClass (需 Nonempty)
        / generatedMonotoneClass_minimal
theorem isSigmaAlgebra_iff_exists_measurableSpace
theorem sigmaGenOf_eq_generateFrom
theorem borelFamily_eq_borel
theorem IsAlgebra.inter_mem / IsAlgebra.diff_mem
theorem IsSigmaAlgebra.iInter_mem / IsSigmaAlgebra.union_mem / .inter_mem / .diff_mem
theorem mem_generatedAlgebra_iff / mem_sigmaGenOf_iff / mem_generatedMonotoneClass_iff
```

## 汇报格式

最后用中文报告：

1. 创建的文件路径、主声明名；
2. 编译命令与结果（贴 `lake env lean` 的最后几行，error 数）；
3. 每个笔记步骤与 Lean `have` 的对应（简短列表）；
4. 按笔记字面推不下去、做了最小修正的地方（笔记行号 + 原文 + 问题 + 修正）；
5. 仍未完成的部分（如有）：具体卡在哪一步、缺什么、估计还需多少行。**不许谎报通过。**
