# Evans《偏微分方程》第 5 章（Sobolev 空间）形式化 —— 目录说明

本目录与 LaTeX 笔记
`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/chapter-05.tex`
一一对应。

## 一、可编译的正式代码

正式代码在
[`LeanProject/MathNote/PDE/`](../../PDE)
（即本目录的同级目录 `PDE/`）。之所以没有按章节拆成子目录，是因为 Lean 的
模块名必须与路径一致，逐个搬动会改变 36 个模块的全名并需要改写全部 import；
现有 `PDE/` 已经就是「Evans 第 5 章」这一本书的目录，等价于按书分文件夹。

模块与 LaTeX 小节的对应关系见 `PDE/README.md`。

## 二、本目录的内容：历史归档

本目录存放的是形式化过程中的**中间材料**，全部以 `.txt` 后缀保存，
**不参与 `lake build`**。原因：

- 338 个 `.lean` 文件里绝大多数是各轮的**检查点快照**（`SI_ckpt_3.lean`、
  `Exercises.bak_ex6_04.lean` 等），与正式代码内容重复；
- 探针文件（`probe*.lean`、`chk*.lean`）只用于当时的 `#check`；
- 若把它们以 `.lean` 放进 `LeanProject/`，lake 会把它们当作库的一部分编译，
  重复声明会直接让整棵编译树失败。

因此按小节分类、改为 `.txt` 存档，需要时复制出来改回 `.lean` 即可使用。

### 章节分类

| 子目录 | 对应 LaTeX |
|---|---|
| `Chapter-05-Sobolev/01-Holder` | `section-01.tex` H"older 空间 |
| `Chapter-05-Sobolev/02-Sobolev-Spaces` | `section-02.tex` Sobolev 空间 |
| `Chapter-05-Sobolev/03-Approximation` | `section-03.tex` 逼近 |
| `Chapter-05-Sobolev/04-DifferenceQuotient-Extension` | `section-04.tex` 差商与扩张定理 |
| `Chapter-05-Sobolev/05-Trace` | `section-05.tex` 迹 |
| `Chapter-05-Sobolev/06-Sobolev-Inequality` | `section-06.tex` Sobolev 不等式 |
| `Chapter-05-Sobolev/07-Compactness` | `section-07.tex` 紧性 |
| `Chapter-05-Sobolev/08-Additional-Topics` | `section-08.tex` 附加课题 |
| `Chapter-05-Sobolev/09-Other-Spaces` | `section-09.tex` 其他函数空间 |
| `Chapter-05-Sobolev/10-Exercises` | `section-10.tex` 习题 |
| `Chapter-05-Sobolev/90-LineIntegral-Tools` | 一维线积分 / 标量链式法则工具（支撑 §5、§6、§8） |
| `Chapter-05-Sobolev/99-Probes-and-Misc` | 探针与未分类 |
| `_tooling/patches` | 499 个 python 补丁脚本（当时用于改写文件，已执行完毕） |
| `_tooling/scripts` | 87 个 shell 脚本（类型检查 / 构建 / 统计） |
| `_tooling/notes` | 各类文本记录 |
| `_tooling/backups` | 旧备份与早期 archive |

### 其中有复用价值的文件

- `01-Holder/holder_cex{,2,3}.lean.txt` —— `MemCkGamma.banach` 原陈述的
  **Lean 验证过的反例**（`√((x−2)²+c_m²)+x` 一族，并证了 `fderiv` 在折点取 0）。
- `04-DifferenceQuotient-Extension/G4vand{,1,2}.lean.txt` —— 反射系数的
  Vandermonde 方程组求解。
- `04-DifferenceQuotient-Extension/dq{,1,2}.lean.txt` —— 差商收敛管线的
  半成品（`dq2` 已搭到只差最后一步的 `hbridge`）。
- `10-Exercises/EX_dev3.lean.txt` —— 习题 13(a)(b)(c) 在只有一条公理
  替代链式法则时的完整推导；后来链式法则真证出来了，可对照。
- `90-LineIntegral-Tools/ScalarChain*.lean.txt` —— 标量链式法则的失败版本
  （`whnf` 病态展开），现役版本见 `PDE/ScalarChain.lean`。
