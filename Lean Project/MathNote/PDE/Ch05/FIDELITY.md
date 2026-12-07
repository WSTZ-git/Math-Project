# 第 5 章忠实翻译协议

本目录是 Evans《偏微分方程》第 5 章 LaTeX 笔记的**逐句忠实形式化**。
与 `MathNote/PDE/` 下旧代码的根本区别只有一条：

> **旧代码是「证明一个正确的命题」，本目录是「核对笔记里的那条推理」。**

因此下列七条是硬约束。

---

## 一、陈述必须逐字对应

Lean 的 `theorem` 陈述必须与 LaTeX 原文的假设、结论、量词顺序、论域**完全一致**。

- 不许加 LaTeX 没有的假设；
- 不许删 LaTeX 有的假设；
- 不许更换载体（例如把「$U$ 上的 $W^{k,p}$」换成「全空间弱导数」）；
- 不许把结论弱化（例如把「对所有 $q<p^*$」换成「存在 $q<p^*$」）。

若某条 Lean 陈述与 LaTeX 不逐字一致，必须在 docstring 里写：

```lean
/-- ⚠ 与笔记不一致（陈述层）
笔记：<原文>
Lean：<本陈述>
原因：<反例 / 不可编码的理由>
```
并在文件末尾的「偏离清单」里登记。

## 二、证明必须逐步对应

LaTeX 的证明按自然段落或 `\textbf{(i)}` `\textbf{Step 1.}` 之类标记分步。
**每一步对应一个具名 Lean 步骤**：

```lean
theorem theorem_xxx ... : <结论> := by
  -- ── Step 1（LaTeX: 笔记第 345–358 行）赋范线性空间
  have step1_norm_axioms : <该步的结论> := by ...
  -- ── Step 2（LaTeX: 笔记第 360–365 行）正定性
  have step2_positive : <该步的结论> := by ...
  ...
  -- ── 组装（LaTeX: 笔记结尾）
  exact ...
```

- 每一步的 `have` 名字用 `stepN_<英文要点>`；
- 注释里写清对应的 LaTeX 行号与原文要点；
- **不许把笔记的二步合成一步**，也不许把一步拆到看不出对应关系；
- 主定理的最后只做「按笔记顺序把步骤接起来」，不含新的实质论证。

## 二·五、载体策略（已解决，务必先读 `S00_Carrier.lean`）

笔记的 $W^{k,p}(U)$ 是「$U$ 上的函数 + 以 $C_c^\infty(U)$ 为检验函数的弱导数」，对应的 Lean 载体是

```lean
extMemWkpOnLoc p k Ω u          -- WeakDeriv/WeakDerivOn.lean:364
```

而库里绝大多数现成机器（半空间反射、扩张、单位分解、差商……）建在**全空间**弱导数的载体

```lean
MemWkpOn p k Ω u
```

上。两者不是同一个谓词，但 `Ch05/S00_Carrier.lean` 已证成桥：

```lean
theorem extMemWkpOnLoc.memWkpOn_of_hasCompactSupport
    (hΩ : IsOpen Ω) (hp : 1 ≤ p) (h : extMemWkpOnLoc p k Ω u)
    (hc : HasCompactSupport u) (hsub : tsupport u ⊆ Ω) : MemWkpOn p k Set.univ u

theorem extMemWkpOnLoc_iff_memWkpOn_of_tsupport_subset   -- 双向形式
theorem ext_wkpENormLoc_eq_wkpENorm                      -- 两个半范数相等
```

**标准做法**（陈述用笔记载体、证明借现有机器）：

1. 定理陈述一律用 `extMemWkpOnLoc p k Ω u`（与笔记一致）；
2. 证明第一步把 `u` 截断成紧支撑：取 `ζ ∈ C_c^∞(Ω)`，`ζ ≡ 1` 于 `tsupport u` 的一个**开邻域**（用 `exists_smoothPartitionOfUnity_compact`）；
3. 对 `ζu` 用桥（它紧支撑于 `Ω`）转成 `MemWkpOn`；
4. 用现有机器（`MemWkpOn` 上的定理）完成证明；
5. 需要范数时用 `ext_wkpENormLoc_eq_wkpENorm` 换回 `wkpENormLoc`。

桥的两个额外假设都是必需的（`S00_Carrier.lean` 文件头有反例）：

- `1 ≤ p`：`p = 0` 时命题为假（`u = 1/|x|`、`Ω = (-1,1)`；Lean 的 Bochner 积分按约定取 0，而 `HasWeakDeriv` 内建 `LocallyIntegrable`）；
- `HasCompactSupport u`：桥要对一切 `|α| ≤ k` 用**同一个**截断。

---

## 三、允许直接引用的外部结论（白名单）

只有下列可以当作已知，不作证明：

1. mathlib 中的实分析 / 测度论 / 拓扑基础（连续、紧、完备、测度、积分的基本性质）；
2. Plancherel 定理与 Fourier 变换的基本性质；
3. Fourier 变换与求导的交换公式 $\widehat{D^\alpha u}=(\mathrm{i}y)^\alpha\widehat u$；
4. $L^p$ 空间的完备性、稠密性、内插；
5. 磨光子的光滑性与标准性质；
6. 项目内已证且**与本节无关**的纯工具引理（如 `MultiIndex` 的组合恒等式、`iterDeriv` 的展开）。

**白名单之外的一切都要证明。** 特别是：

- 笔记里证过的东西，不许换成另一条路线；
- 笔记里用某个引理，Lean 必须用该引理的 Lean 版本（若没有，就先补那个引理，按其证明再翻译）；
- 不许用「这是显然的」「mathlib 里应该有」搪塞。

## 四、走不通时的处理

先分清是 Lean 的问题还是笔记的问题：

- **Lean 编码问题**（载体、记号、缺中间引理、写法绕路、命名与组织）：**直接改 Lean，不记录、不标注、不汇报**；
- **笔记本身的问题**（陈述为假 / 证明跳步 / 论证有误）：**直接按最小修正做下去**，不停下、不写偏离清单、不在 docstring 标 `⚠`。把这一条记下来，收尾时按 `Lean Project/AGENTS.md` 第 10 节的口径汇报给用户。

判据：只有「按笔记的字面意思推不出下一步」才算笔记的问题。三类判据：

| 类型 | 判据 |
|---|---|
| 陈述为假 | 能给出反例 |
| 证明跳步 | 某步的论断按字面推不出下一步，但结论可能仍真 |
| 论证有误 | 该步的论断本身不成立 |

**用户要的就是这份「笔记中的问题」清单** —— 这是做形式化的唯一目的。

## 五、交叉引用与顺序

- LaTeX 的 `\label{...}` 写进 Lean 的 docstring，格式：`LaTeX: \label{theorem:ch05-holder空间Banach}`；
- LaTeX 引用的 `\cref` / `\eqref` 在 Lean 里对应为对相应 Lean 声明的引用，**保持引用关系**（若笔记引用 Lemma X 的第 (ii) 条，Lean 也要引用 Lemma X 的 (ii)，不能用它的整体）；
- **证明顺序**必须与笔记相同：若笔记先证 (i) 再证 (ii)，Lean 的 `have` 顺序也必须是 (i)(ii)。

## 六、文件与命名

```
MathNote/PDE/Ch05/
├── FIDELITY.md              本协议
├── S01_Holder.lean          对应 section-01.tex
├── S02_WeakDeriv.lean       对应 section-02.tex
├── ...
└── Ch05Notes.lean           汇总 import
```

每个文件开头写：

```lean
/-!
# 第 5 章 §N <节标题>

对应 LaTeX：`contents/Chapter-05/section-0N.tex`

## 环境清单
| LaTeX | Lean | 步数 |
|---|---|---|
| `definition:...` | `MemXxx` | — |
| `theorem:...`   | `theorem_xxx` | 12 |
| `remark:...`    | — | 说明性，无数学内容 |
-/
```

## 七、验收

每完成一个文件：

```bash
cd "/home/sk2063/Math Project/Lean Project"
lake env lean MathNote/PDE/Ch05/S0N_*.lean     # 必须 0 error
bash MathNote/PDE/Archive/_tooling/scripts/build.sh
bash MathNote/PDE/Archive/_tooling/scripts/sorrycount.sh   # 必须 0
```

并报告：

- 该节 LaTeX 行数 / Lean 行数（得出扩写比）；
- 环境清单里每一条的对应情况；
- 偏离清单（`⚠` 项）逐条；
- `#print axioms` 结果。
