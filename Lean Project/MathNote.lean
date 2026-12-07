/-
MathNote 库的根入口。
当前内容：
- Evans《偏微分方程》第 5 章（Sobolev 空间）的 Lean 4 形式化，源文件在 MathNote/PDE/ 下；
- 《Measure Theory and Nonlinear Evolution Equations》第一章 §1.2（集族）的形式化，
  源文件在 MathNote/MeasureTheory/ 下。

构建：`lake build`（默认目标即本库）或 `lake build MathNote.PDE.Chapter5`
-/
import MathNote.PDE.Chapter5
import MathNote.MeasureTheory.Chapter1
