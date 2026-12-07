# 第 5 章笔记中发现的数学问题

本文件汇总在逐句形式化过程中发现的**笔记本身的数学问题**。
每条都给出位置、原文、问题、以及反例或正确论证。

> **§5.8 与 §5.9 的问题已直接修正进 LaTeX 笔记**（只动了 `section-08.tex` 与 `section-09.tex`，其他章节未动）。修正清单见文末「§5.8 / §5.9 已修正项」。下文其他小节的条目仍待处理。

---

## §5.8 / §5.9 已修正项（已写入 LaTeX）

| 条目 | 位置 | 修正 |
|---|---|---|
| 7 | §5.8 Hardy | 「$u\in C^\infty(B(0,r))$」改为 $u\in C^\infty(\overline{B(0,r)})$ |
| 29 | §5.8 Hardy | $g=1/\lvert x\rvert$ 在球心无定义：改在环域 $A_\varepsilon$ 上用 Green 恒等式，内边界项 $O(\varepsilon^{n-2})\to0$（$n\ge3$），再令 $\varepsilon\to0$ |
| 40 | §5.8 Hardy | Fatou 需 a.e. 收敛：先由 Riesz 定理取子列 $u_{m_k}\to u$ a.e.，对该子列用 Fatou |
| — | §5.8 Hardy 第 219 行 | 「二元函数」改为「二次函数」；「$\lambda$ 最大只可取 $1/4$」补上理由（对所有 $n\ge3$ 取 $\lambda_{\max}$ 的下确界） |
| 28 | §5.8 Poincaré | Rellich 引用处补注：$n=1,p=1$ 时情形 (2) 的证明需单独处理（一维 ACL + Arzelà–Ascoli） |
| 3 | §5.9 定理 4 Step 1 | 「$V\supset U$」改为「$U\Subset V$」并说明理由 |
| 36 | §5.9 定理 4 Step 1 | $\overline u\in L^2(0,T;H^2(V))$ 的强可测性补出（$E$ 在 $H^2$ 上连续 + 强可测） |
| 30, 31 | §5.9 定理 4 Step 1 | 「考虑差商……$E$ 是有界线性算子」改写为「CLM 与 Bochner 积分交换」，并点明 $k=0$（$L^2$）尺度的有界性来自显式公式 |
| 32, 34, 41, 42 | §5.9 定理 4 Step 2 | 「暂时设 $\overline u$ 光滑」**不可实现**（$Eu$ 只匹配到 $C^{m+1}$），改为 $t$ 方向磨光给出严格恒等式再取 $\varepsilon\to0$ |
| 39 | §5.9 定理 4 Step 2 | 分部积分的第二因子 $\overline u'\in H^1$ 不是试验函数，补上 $C_c^\infty$ 稠密性逼近 |
| 37 | §5.9 定理 4 Step 2 | 明确右端为 $-2\int\Delta\overline u\,\overline u'$，并说明 $D\overline u'$ 一般不存在 |
| 2 | §5.9 定理 4 Step 2 | 「积分并回忆上述两估计」的循环：改为取 $t_0$ 为最小值点从 $t_0$ 积到 $t$ |
| — | §5.9 定理 4 Step 2 | 补出零阶部分（对 $X=L^2(U)$ 用抽象微积分） |
| 33 | §5.9 定理 4 Step 3 | 补出 (i)：对每个 $\lvert\alpha\rvert\le m$ 取连续代表元，取**有限个**零测集之并 |
| 35 | §5.9 定理 4 Step 3 | 补出 $v'=D^\alpha u'$ 需二维分部积分 |
| 4 | §5.9 $H^{-1}$ 刻画 | 补 $u=0$ 分支（除法无意义） |
| 5 | §5.9 更多微积分 Step 3 | 「作一些简单估计」写成具体推导 |
| 6 | §5.9 第 376 行 | 两处悬空 `\eqref` 已加标签并改指 |

---

## §5.1 Hölder 空间

### 1. `section-01.tex` 第 122–126 行 —— 由「导数无界」推「不可微」，推理不成立

**原文**（环境 `examples`，$u(x)=\lvert x\rvert^\gamma$，$0<\gamma<1$，$U=(-1,1)$）：
> 由于 $\gamma-1<0$，当 $x\to0^+$ 时，$u'(x)=\gamma x^{\gamma-1}\to+\infty$。这意味着该函数在 $x=0$ 处的导数趋于无穷大，因此它在原点不可微。

**问题**：「导数在 $0$ 附近无界」推不出「在 $0$ 处不可微」。

**反例**：
$$f(x)=x^2\sin\frac{1}{x^2}\quad(x\ne0),\qquad f(0)=0 .$$
则 $f'(0)=\lim_{x\to0}\dfrac{x^2\sin(1/x^2)}{x}=\lim_{x\to0}x\sin\dfrac{1}{x^2}=0$，故 $f$ 在 $0$ 处**可微**；
但
$$f'(x)=2x\sin\frac{1}{x^2}-\frac{2}{x}\cos\frac{1}{x^2}\quad(x\ne0)$$
在 $0$ 的任何邻域内**无界**。

**结论仍真**（$\lvert x\rvert^\gamma\notin C^1(\overline U)$），正确论证二选一：

1. 差商 $\dfrac{u(t)-u(0)}{t}=\dfrac{\lvert t\rvert^\gamma}{t}=t^{\gamma-1}\to+\infty$（$t\to0^+$），故差商极限不存在，$u$ 在 $0$ 处不可微；
2. 若 $u\in C^1(\overline U)$，则 $u'\in C(\overline U)$ 在 $U$ 的有界子集上一致连续、从而有界，与 $\gamma x^{\gamma-1}\to+\infty$ 矛盾。

---

## §5.9 其他函数空间

### 2. `section-09.tex` 第 365–369 行 —— `theorem:ch05-更好空间映射` 证明第 2 步的积分是循环论证

**原文**：
> 分部积分时没有边界项，因为延拓 $\overline u=Eu$ 在 $V$ 中有紧支集。积分并回忆上述两估计，得
> $$\max_{0\leqslant t\leqslant T}\|u(t)\|_{H^1(U)}\le C\bigl(\|u\|_{L^2(0,T;H^2(U))}+\|u'\|_{L^2(0,T;L^2(U))}\bigr).$$

**问题**：前面算出的是
$$\Bigl|\frac{\mathrm d}{\mathrm dt}\int_V|D\overline u|^2\Bigr|\le C\bigl(\|\overline u\|^2_{H^2(V)}+\|\overline u'\|^2_{L^2(V)}\bigr).$$
对 $t$ 从 $0$ 积到 $t$ 得
$$\|D\overline u(t)\|^2\le\|D\overline u(0)\|^2+C\int_0^T\bigl(\|\overline u\|^2_{H^2}+\|\overline u'\|^2_{L^2}\bigr),$$
右端的 $\|D\overline u(0)\|^2$ 恰是待估量在 $t=0$ 处的值，而估计要对**一切** $0\le t\le T$ 成立（含 $t=0$），故按字面积分是循环论证。

**修正**：取 $t_0\in[0,T]$ 使
$$\|D\overline u(t_0)\|^2\le\frac1T\int_0^T\|D\overline u(s)\|^2\,\mathrm ds,$$
再从 $t_0$ 积到 $t$。这正是同一笔记中定理 3（`theorem:ch05-更多微积分`）证明第 3 步「对 $s$ 积分」用过的同一手法，此处漏写。

**附带缺口**：上面只算了 $\int_V|D\overline u|^2$；而 $\|\cdot\|_{H^1}=\|\cdot\|_{L^2}+\|D\cdot\|_{L^2}$ 的零阶部分 $\|\overline u(t)\|_{L^2}^2$ 没有任何交代，需另对 $X=L^2(U)$ 用定理 2（抽象微积分）单独处理。

### 3. `section-09.tex` 第 348 行 —— `theorem:ch05-更好空间映射` 证明第 1 步的假设不足

**原文**：
> 我们选有界开集 $V\Supset U$，然后如 `theorem:ch05-扩张定理` 构造相应延拓 $\overline u=Eu$。

**问题**：第 365 行要用「$\overline u=Eu$ 在 $V$ 中**有紧支集**」（否则分部积分出边界项）。仅 $V\supset U$ 不够，须 $\overline U\subseteq V$（即 $U\Subset V$，或 $U\subset\subset V$）。

**修正**：把「$V\Supset U$」改为「$U\Subset V$」（$\overline U\subseteq V$）。

### 4. `section-09.tex` 第 110–113 行 —— `theorem:ch05-H-1刻画` 证明第 3 步未处理 $u=0$

**原文**：
> 在 \eqref{eq:ch05-H-1-Riesz展开} 中令 $v=\dfrac{u}{\|u\|_{H_0^1}}$。

**问题**：当 Riesz 代表 $u=0$ 时该除法无意义（此时 $f_0=f_i=0$、$f=0$，结论 $0\ge0$ 平凡）。同一证明第 2 步（第 88 行）显式处理了同类除法，此处漏掉。

**修正**：先设 $u\ne0$，$u=0$ 时结论平凡。

### 5. `section-09.tex` 第 324 行 —— `theorem:ch05-更多微积分` 证明第 3 步的推导缺失

**原文**：
> 回忆不等式 $\lvert\langle u',u\rangle\rvert\le\|u'\|_{H^{-1}}\|u\|_{H^1_0}$，并作一些简单估计。

**问题**：「作一些简单估计」不可核对。实际需要：对 $s\in[0,T]$ 积分能量恒等式得
$$T\|u(t)\|^2\le\|u\|^2_{L^2(0,T;L^2(U))}+2T\|u'\|_{L^2(0,T;H^{-1}(U))}\|u\|_{L^2(0,T;H^1_0(U))},$$
再用 $2ab\le a^2+b^2$ 与 Hölder，才能得到只依赖 $T$ 的常数。

**修正**：把这几步写出来。

### 6. `section-09.tex` 第 376 行 —— 悬空引用

**原文**：两次 `\eqref{align:ch05-H1估计}`，但全文件**没有** `\label{align:ch05-H1估计}`，PDF 显示「??」。

**问题**：第一处应指 $m=0$ 的估计（第 346–350 行那个 `align`，本来就没标签）；第二处应指定理陈述中的 (ii)（第 335–339 行，也没有标签）。

**修正**：给这两处加标签，并把第二处引用改成指向 (ii)。

---

## §5.8 补充讨论（Poincaré、Hardy、Fourier 刻画 H^k、H^s）

### 7. `section-08.tex` 第 137 行 —— `theorem:ch05-Hardy` 的 Green 恒等式缺少边界上的正则性

**原文**：
> 先设 $u\in C^\infty(B(0,r))$。……由 Green 恒等式，对 $\bm F=\dfrac{u^2x}{|x|}$ 和 $g=\dfrac1{|x|}$ 有
> $$\int_{B(0,r)}\bm F\cdot\nabla g=\int_{\partial B(0,r)}g\,\bm F\cdot\nu\,dS-\int_{B(0,r)}g\,\nabla\cdot\bm F .$$

**问题**：证明跳步。边界积分 $\int_{\partial B(0,r)}u^2/r\,dS$ 与散度定理都需要 $u$ 在**闭球** $\overline{B(0,r)}$ 上有定义且 $C^1$（至少要有迹），而字面假设只给**开球内**光滑，边界项没有定义，Green 恒等式不能直接使用。结论本身为真。

**修正**：把第 137 行改为 $u\in C^\infty(\overline{B(0,r)})$ —— 这正是第 230 行逼近论证所用的空间。

**已核对无误的部分**（列出以说明检查确实做了）：Hardy 常数优化 $\lambda=\varepsilon(n-2-\varepsilon)=1/4$、$\varepsilon=\frac{(n-2)-\sqrt{(n-3)(n-1)}}{2}$、$C=n\varepsilon=\frac{n}{2(n-2+\sqrt{(n-3)(n-1)})}$（$n=3$ 时取到 $3/2$）；第 186 行那个看似反号的项（代入后符号一致）；第 237–248 行迹不等式的常数 $\frac{n+\sqrt{n^2+4}}{2}$；`lemma:多项式等价` 四段（含 $k=0$ 单独验证的必要性）；第 569–587 行反例的全部数值（$40001^2/504030201$、$\sqrt{50}$）；Poincaré 与 $W^{1,n}\hookrightarrow BMO$ 的极限与指数抵消。

---

## 笔记结构的调整（已做）

`subsection:ch05-a.e.可微`（含 `definition:ch05-可微`、`theorem:ch05-a.e.可微`、`theorem:ch05-Rademacher`）原在 `section-08.tex`，但其证明用的是 `corollary:ch05-Morrey局部估计`，属于 §5.6。已移到 `section-06.tex` 的 §5.6 末尾（`section-06.tex:785–842`）。

> 上面这一次「a.e.可微 从 §5.8 移到 §5.6」已被 2026-12-07 17:56 的零前向引用重排**取代**：
> `corollary:ch05-Morrey局部估计` 本身依赖 §5.8 的 Poincaré 不等式，所以只把 a.e.可微 搬到 §5.6
> 会把前向引用留给 Morrey 局部估计。本次把 Morrey 局部估计连同 a.e.可微 整节一起移回 §5.8，
> 见下。

### 零前向引用重排（2026-12-07 17:56，`AGENTS.md` §2.5.8 第 8 条）

扫描口径与完整清单见 `ENV_AUDIT.md` §17.2（抽取全章 statement 环境的 `\label` 与行号，
对每个 `proof` 段抽取 `\cref/\hyperref/\eqref/\ref` 的全部目标，按全序找「证明 → 其后的 label」）。
重排前构成依赖的违规边共 2 条，另 2 条指向图对象、10 处是非证明文字里的导览/举例引用。移动如下。

1. **§5.6 → §5.8**：`corollary:ch05-Morrey局部估计`（原 `section-06.tex:800–810`）连同
   `subsection:ch05-a.e.可微` 整节（`definition:ch05-可微`、`theorem:ch05-a.e.可微` 及其后的 `remark`、
   `theorem:ch05-Rademacher`、`lemma:ch05-局部弱导数分部积分`、`corollary:ch05-Ck11到Wkinfty`，
   原 `section-06.tex:800–1228`）整体移到 `section-08.tex` 的 Poincaré 小节之后
   （现 `section-08.tex:119–486`，小节标题在 238）。
   **原因**：`corollary:ch05-Morrey局部估计` 的球内形式（证明的 Step 2）依赖 `theorem:ch05-Poincare`；
   Poincaré 的证明又依赖 §5.7 的 `theorem:Rellich--Kondrachov紧性定理`，因此 Poincaré 无法前移到 §5.6，
   只能把依赖它的整块后移。块内其余环境依次依赖这个推论（a.e.可微 → Rademacher → 局部弱导数分部积分
   → $C^{k-1,1}\subset W^{k,\infty}$），必须一起移。移动后 §5.6 只含 Sobolev 不等式
   （GNS、Morrey、一般 Sobolev 不等式），与 Evans 原书 §5.6 的结构一致；a.e.可微与 Rademacher
   回到 §5.8（Evans §5.8.2）。

2. **§5.9 内部前移**：`lemma:ch05-Bochner乘积可测`（原 `section-09.tex:393–467`）前移到
   `remark:ch05-Bochner强可测` 之前（现 `section-09.tex:379–453`）。
   **原因**：该 remark 的 (iii) 原先引用位于其后 5 行的这条引理；前移后成为向后引用，内容一字未改。

另：`section-04.tex:1174`、`:1271` 两处对 `theorem:ch05-Rademacher` 的前向引用，在 `restruct`
把 `lemma:ch05-局部弱导数分部积分` 搬到 Rademacher 之后（并最终随本次重排进入 §5.8）时已经消失；
本次没有改动 `section-04.tex`。

重排后：证明段内指向「结论/定义」的前向引用 = **0**；仍存在的前向引用只有 2 处指向 `figure`
（不在 §2.5.8 第 8 条的对象内）与 10 处导览/举例文字（例外）。编译两遍：578 页 / 0 error /
`multiply defined` 0 / 未定义引用 **8 处 / 7 个 label**（`Reference` 5 条 + `Hyper reference` 3 条，全部跨书，与重排前逐项相同）/ PDF 中 `??` 5 处（同上）。

同时修掉 `section-08.tex` 里一处嵌套 `remark`（`remark:ch05-常数反例` 包着 `remark:ch05-阶数分组`，是非法嵌套）。

`section-09.tex:376` 的两处悬空引用 `\eqref{align:ch05-H1估计}` 已修：给定理 (ii) 与 $m=0$ 估计分别加标签，第二处引用改指 (ii)。

---

## §5.5 迹定理

### 8. `section-05.tex` 第 675 行（`Step 8`）—— 截断函数的支撑选错

**原文**：
> 由于 $v_i$ 的支集紧含于 $\overline{B_i^+}$ 且与球面片 $\partial B(0,r_i)\cap\{y_n>0\}$ 有正距离，取 $\chi\in C^{\infty}_{c}(B_{i}^{+})$ 使 $\chi=1$ 于 $\operatorname{spt}v_{i}$ 的一个邻域。

**问题**：所给条件只保证 $\operatorname{spt}v_i$ 离开**球面片**，没有保证它离开**平面片** $\{y_n=0\}$。而 $v_i=(\zeta_iu)\circ\Psi_i$ 的支集可以贴住 $\{y_n=0\}$（$\zeta_i$ 在 $\partial U\cap W_i$ 上非零、$u$ 在边界附近非零时即如此）。此时不存在这样的 $\chi$：$C_c^\infty(B_i^+)$ 的函数在 $\{y_n\le0\}$ 上恒为零，而「$\operatorname{spt}v_i$ 的一个 $\mathbb R^n$-邻域」必含 $y_n<0$ 的点。

**修正**（结论不变）：$\chi$ 只须取 $C^{\infty}_{c}(B(0,r_i))$，不必落在 $B_i^+$ 内。因为 $w_j\in C^{\infty}_{c}(\mathbb R^n_+)$ 的支集本就与 $\{y_n=0\}$ 有正距离，$\chi w_j$ 仍紧含于 $B_i^+$。

### 9. `section-05.tex` 第 537–546 行（`Step 6`）—— 用待证的结论证结论（循环）

**原文**：用
$$\|\widetilde{w_j}-\widetilde w\|^p_{W^{m,p}(\mathbb R^n)}=\sum_{|\alpha|\le m}\|\widetilde{D^\alpha w_j}-\widetilde{D^\alpha w}\|^p_{L^p(\mathbb R^n)}$$
去证「$w$ 的零延拓 $\widetilde w$ 属于 $W^{m,p}(\mathbb R^n)$」。

**问题**：写出的 $\widetilde{D^\alpha w}$ 必须是 $\widetilde w$ 的 $\alpha$ 阶**弱导数**，而这正是该段要证的结论 —— 等式在 $|\alpha|\ge1$ 时预设了结论。

**修正**（结论不变）：已知 $\widetilde{w_j}\to\widetilde w$ 于 $L^p$、$\widetilde{D^\alpha w_j}$ 在 $L^p$ 中 Cauchy。对 $\phi\in C^\infty_c(\mathbb R^n)$ 把恒等式
$$\int\widetilde{w_j}\,D^\alpha\phi=(-1)^{|\alpha|}\int\widetilde{D^\alpha w_j}\,\phi$$
取极限，即得 $\widetilde w$ 的 $\alpha$ 阶弱导数为 $\widetilde{D^\alpha w}$，从而 $\widetilde w\in W^{m,p}(\mathbb R^n)$。

---

## 依赖的、笔记只引用不证明的外部定理

`section-05.tex` 第 136–142 行的 `eq:ch05-证明-曲面Jacobi` 用的是**一般 $C^1$ 映射的 Hausdorff 面积公式**。笔记此处只引用、不证明，且 Mathlib v4.36 没有它（只有线性情形）。形式化时同样作为已知引用，不作证明。

---

## §5.6 Sobolev 不等式

### 10. `section-06.tex` 第 799–801 行 —— `theorem:ch05-a.e.可微` 的陈述按字面为假

**原文**：
> 设 $n\in\mathbb N$，$U$ 是 $\mathbb R^n$ 中的开集，$u\in W^{1,p}_{\mathrm{loc}}(U)$，其中 $n<p\le\infty$。则 $u$ 在 $U$ 中几乎处处可微，且其梯度几乎处处等于其弱梯度。

**问题**：$W^{1,p}_{\mathrm{loc}}$ 只约束 **a.e. 等价类**，而「可微」是**逐点**性质，结论对代表元的选取不成立。

**反例**：取 $N=\bigcap_{k}\bigcup_{q\in\mathbb Q^n}B(q,\varepsilon_{k,q})$，其中 $\sum_q|B(q,\varepsilon_{k,q})|<1/k$。则 $N$ 是 $G_\delta$ 零测集；由 Baire 纲定理 $N$ 稠密，而 $N^{\mathsf c}$ 也稠密（否则某个球含于零测集 $N$）。令 $u=\mathbf 1_N$：因 $u=0$ a.e.，故 $u\in W^{1,p}_{\mathrm{loc}}(\mathbb R^n)$（弱梯度为 $0$，任意 $p$，含 $p>n$）；但 $u$ 在每一点都不连续，从而**处处不可微**。

**修正**：第 802–804 行的 remark「我们总把 $u$ 与其连续等价形等同」正是缺失的约定。结论应写成：「存在 $u$ 的连续等价形 $u^*$（$n<p<\infty$ 时由 `theorem:ch05-W1p有界估计` 给出），$u^*$ 在 $U$ 中 a.e. 可微，且其梯度 a.e. 等于弱梯度。」

### 11. `section-06.tex` 第 314–315 行 —— `corollary:Sobolev嵌入Lqq大于n` 第 3 步跳步

**原文**：
> 设 $u\in W^{1,n}(\mathbb R^n)$。由光滑函数的局部逼近定理……存在 $u_\varepsilon\in C^\infty(\mathbb R^n)\cap W^{1,n}(\mathbb R^n)$……对 $u_\varepsilon$ 应用 Step 2 的估计。

**问题**：Step 2 的估计（第 237 行起）只对 $u\in C_c^1(\mathbb R^n)$ 证明，而磨光得到的 $u_\varepsilon$ 一般**没有紧支集**，不能直接代入该估计。

**修正**：先对截断 $\zeta_Ru$（$\zeta_R\in C_c^\infty$、$\zeta_R\equiv1$ 于 $B(0,R)$）用 Step 2，再令 $R\to\infty$ 并用 Fatou 引理；或直接用 $C_c^\infty(\mathbb R^n)$ 在 $W^{1,n}(\mathbb R^n)$ 中的稠密性逼近。

### 12. `section-06.tex` 第 646–650 行 —— `theorem:ch05-W1p有界估计` 的 $p=\infty$ 分支跳步

**原文**：
> 由 Morrey 不等式（$p=\infty$ 情形），$\overline u$ 有一个 Lipschitz 连续等价形 $u^*\in C^{0,1}(\mathbb R^n)$。

**问题**：`theorem:Morrey不等式` 的假设是 $u\in C^1(\mathbb R^n)$（第 430 行），而此处 $\overline u=Eu$ 只是 $W^{1,\infty}(\mathbb R^n)$ 的元素，Morrey 不等式不能直接作用于它；「$W^{1,\infty}$ 有 Lipschitz 代表元」需要另证。

**修正**：沿各坐标线的绝对连续性 + 弱导数的 $L^\infty$ 界，或对 $\overline u$ 磨光后用 Morrey 再取极限。

### 24. `section-06.tex` 第 977 行 —— `theorem:ch05-一般Sobolev不等式` (ii) 的 `p = ∞` 分支只覆盖 `k = 1`

**原文**：
> 当(ii)中 $p=\infty$ 时,结论就是 Morrey 不等式中 $p=\infty$ 的情形,显然成立.故下设 $p<\infty$.

**问题**：证明跳步。$p=\infty$ 时 $n/p=0$ 是整数，故 $\gamma$ 可取任一 $(0,1)$ 中的数，结论是
$u\in C^{k-1,\gamma}(\overline U)$（$k>n/p=0$ 即 $k\geqslant1$）。而 `theorem:Morrey不等式` 的
$p=\infty$ 情形只给出 $u\in C^{0,1}$，即仅 $k=1$ 的情形；$k\geqslant2$ 时结论涉及
$u$ 的 $1,\dots,k-1$ 阶导数的 Hölder 连续性，Morrey 不等式对它没有提供任何信息。

**修正**（结论不变）：$p=\infty$ 时改用 `corollary:ch05-Wkinfty代表元`
（§5.4，L1107–1405）：$u\in W^{k,\infty}(U)$ 有代表元 $\tilde u\in C^{k-1,1}(U)$，且
$\|\tilde u\|_{C^{k-1,1}}\leqslant C\|u\|_{W^{k,\infty}(U)}$，再用 $C^{k-1,1}\subseteq C^{k-1,\gamma}$
（$\gamma<1$）。这一步在笔记中确有证明（位于 §5.4），只是此处引错了定理。

---

## §5.3 磨光与逼近

### 13. `section-03.tex` 第 434、486 行 —— 单位分解引理中 $n=0$ 的退化情形

**原文**：
> 行 434：「由于 $V_i$ 是有界开集，$\mathbb R^n\setminus V_i$ 是非空闭集」
> 行 486：「$b_i:=\operatorname{dist}(K_i,\mathbb R^n\setminus V_i)>0$」

**问题**：「$V_i$ 有界 $\Rightarrow$ $\mathbb R^n\setminus V_i\ne\varnothing$」只在 $n\ge1$ 时成立。$n=0$ 时 $\mathbb R^0$ 是单点空间，取 $U=V_0=\{0\}$（单元素覆盖）：$V_0$ 开、$\overline{V_0}=\{0\}$ 紧且 $\subseteq U$、覆盖与局部有限性都成立，但 $\mathbb R^0\setminus V_0=\varnothing$，于是 $a_0\equiv0$、$A\equiv0$、$b_0=\operatorname{dist}(K_0,\varnothing)=0$、$r_0=0$，$\varphi_0=\eta_{r_0}*\chi_{E_0}$ 无定义。

**结论仍真**（取 $\zeta_0\equiv1$，$\operatorname{spt}\zeta_0=\{0\}$）。**处理**：只需在引理开头补一句 $n\ge1$（Evans 全章默认如此），或把 $\mathbb R^n\setminus V_i\ne\varnothing$ 显式列为假设。

对 $n\ge1$ 的推理无任何影响。

---

## §5.2 弱导数

### 14. `section-04.tex` 第 3333–3345 行 —— 「连续弱导数就是经典导数」的证明循环

**原文**（环境 `proposition:ch05-连续弱导数`）：
> 对 $0<\lvert h\rvert<\delta$，由微积分基本定理，$v(x+he_i)-v(x)=\int_0^h D_iv(x+te_i)\,\mathrm dt$。

**问题**：此处只知道 $v$ 连续、$D_iv$ 是 $v$ 在**弱意义**下的一阶偏导数，尚未证明 $v$ 沿 $x_i$ 方向经典可微，微积分基本定理没有可作用的对象；该式本身正是待证结论的一部分（「$\partial_iv$ 存在且等于 $D_iv$」）。

缺的一步是「弱导数 + 连续性 $\Longrightarrow$ 线段公式」：对弱恒等式作 Fubini 分解，或磨光后取极限。结论仍真。

**修正**：先证线段公式
$$v(x+he_i)-v(x)=\int_0^h D_iv(x+te_i)\,\mathrm dt,$$
再由此得经典偏导数存在且等于弱导数。项目里 `Tools/LineIntegral.lean` 的 `lineIntegral_sub_eq_integral_of_hasWeakDeriv'` 正是补出的这一步（截断升为全空间弱导数 + Fubini + 一维变分引理）。

---

## §5.4 差商与扩张定理

### 15. `section-04.tex` 第 2580–2600 行 —— 扩张定理证明里同一个常数 $C_1$ 被正向与反向各用一次

**原文**：
$$\|\overline u_i\|_{W^{k,p}(W_i)}\le C_1\|\overline u_i'\|_{W^{k,p}(B_i)}\le C_1C_0\|u_i'\|_{W^{k,p}(B_i^+)}\le C_1^2C_0\|u\|_{W^{k,p}(W_i\cap U)} .$$

**问题**：最后一步是把 `proposition:ch05-复合Wkp` 用在**反方向** $u_i'=u\circ\Psi_i$（$\Psi_i=\Phi_i^{-1}$）上，但那里给出的常数取决于 $D\Phi_i^{-1}$ 的上界与逆映射行列式的界，一般与本步正向所用的 $C_1$（取决于 $D\Phi_i$ 与其行列式）**不是同一个数**。写成 $C_1^2$ 隐含了两者相等。

**修正**（结论不变）：两个方向各记一个常数 $C_1$ 与 $\tilde C_1$，取 $C' := C_1\tilde C_1C_0$。结论「存在只依赖 $n,k,p,\Phi_i$ 的常数」不受影响。

### 47. `section-04.tex` `corollary:ch05-Wkinfty代表元` 的 `⟸`（原 Step 6）—— $C^{k-1,1}\Longrightarrow W^{k,\infty}$ 缺一次局部分部积分（已修正）

**原文**（原第 1353–1379 行）：
> 对 $|\alpha|=k$，记 $\alpha=\beta+e_i$，$|\beta|=k-1$。由 $\widetilde u\in C^{k-1,1}(\overline U)$ 知 $D^\alpha\widetilde u$ 是 Lipschitz 函数……由 `corollary:ch05-Lipschitz-W1infty`，得 $D_iD^\beta\widetilde u\in L^\infty(U)$，……因此对一切 $|\alpha|\leqslant k$，有……结合两式知 $\widetilde u\in W^{k,\infty}(U)$。

**问题**（三处）：
1. **证明跳步**：$C^{k-1,1}$ 只给出**经典**导数信息，而 $W^{k,\infty}$ 要求**弱**导数。「$D_iD^\beta\widetilde u$ 是 $D^\beta\widetilde u$ 的经典偏导数、且 $D^\beta\widetilde u$ 局部 Lipschitz $\Longrightarrow$ 它同时是 $D^\beta\widetilde u$ 的弱导数」是 ACL/Rademacher 型的局部分部积分结论，原文未证，Evans 原文也默认。
2. **引理用超范围**：`corollary:ch05-Lipschitz-W1infty` 的假设是「$U$ **有界**开集」，而本推论的 $U$ 只是非空凸开集（可以无界，例如 $U=\mathbb R^n$）。
3. 原文写 $\|\widetilde u\|_{W^{k,\infty}(U)}=\sum_{|\alpha|\leqslant k}\|D^\alpha\widetilde u\|_{L^\infty(U)}$，其中 $|\alpha|=k$ 的经典导数在 $\widetilde u$ 只有 $C^{k-1,1}$ 时只几乎处处存在，这层 a.e. 未说明。

**修正**（已写入 LaTeX，结论不变）：在 `corollary:ch05-Wkinfty代表元` 之前新增引理 `lemma:ch05-局部弱导数分部积分`（`section-04.tex` 第 1108–1301 行，陈述 1108–1131、证明 1132–1301）：设 $U$ 开、$k\geqslant1$、$v:U\to\mathbb R$，若对每个 $|\alpha|\leqslant k-1$，$v$ 的 $\alpha$ 阶经典偏导数在 $U$ 上处处存在且在 $U$ 中局部 Lipschitz 连续，则对每个 $|\alpha|\leqslant k$，$v$ 在 $U$ 上有 $\alpha$ 阶弱导数 $g_\alpha$，且 $g_\alpha$ 在经典导数存在处等于经典导数（低阶时处处相等；阶 $k$ 时由 Rademacher 定理几乎处处相等）。证明分两步：$k=1$ 用局部分部积分（McShane 延拓 + 差商分部积分 + 控制收敛），一般 $k$ 对 $|\alpha|$ 归纳。Step 6（现第 1532–1615 行）随之改写：低阶用 $\|g_\alpha\|_{L^\infty(U)}=\|D^\alpha\widetilde u\|_{L^\infty(U)}\leqslant\|\widetilde u\|_{C^{k-1,1}(\overline U)}$；阶 $k$ 直接用 Lipschitz 半范数控制方向导数，$|\partial_i(D^\beta\widetilde u)(x)|\leqslant[D^\beta\widetilde u]_{C^{0,1}(\overline U)}$，不再用 `corollary:ch05-Lipschitz-W1infty`，故 $U$ 无界也无影响。

Lean 声明：`MathNote/PDE/Ch05/S04ad_ACL.lean` 的 `extHasWeakDerivMultiOn_iterDeriv_of_locallyLipschitzOn`（新增引理）、`iterDeriv_cons_apply_eq_of_hasFDerivAt`（弱导数与经典导数的点点一致）、`hasWeakDerivByParts_iterDeriv_of_locallyLipschitzOn`（引理的积分形式）、`extMemWkpOnLoc_of_cLipNorm_lt_top`（改写后的 Step 6）、`Wkinfty_iff_cLipNorm_rep`；`#print axioms` 只有三条标准公理。


---

## §5.3 逼近（补充：`proposition:ch05-复合Wkp`）

### 16. `section-03.tex` 第 1802–1809 行（`eq:ch05-复合显式`）—— 向量值因子的乘积没有定义

**原文**（`proposition:ch05-复合Wkp` 的显式公式）：
$$D^{\alpha}(u\circ\Phi)(x)
=\sum_{\beta}\sum_{\gamma^{1},\cdots,\gamma^{|\beta|}}
c_{\alpha,\beta,\gamma^{1},\cdots,\gamma^{|\beta|}}
(D^{\beta}u)(\Phi(x))\prod_{r=1}^{|\beta|}D^{\gamma^{r}}\Phi(x).$$

**问题**：$D^{\gamma^r}\Phi(x)\in\mathbb{R}^n$ 是**向量**，$\prod_r D^{\gamma^r}\Phi(x)$ 按字面没有定义（$n>1$ 时）。

**修正**：每个因子还要指定分量下标 $l_r\in\{1,\cdots,n\}$，右端应为
$$\sum_{\beta}\sum_{\gamma^{r},l_r}
c_{\alpha,\beta,\gamma^{1},\cdots,\gamma^{|\beta|},l_1,\cdots,l_{|\beta|}}
(D^{\beta}u)(\Phi(x))\prod_{r=1}^{|\beta|}D^{\gamma^{r}}\Phi_{l_r}(x),$$
即系数也依赖这组分量下标。（Step 2 递推式中「第一类项」的 $\beta'=\beta+e_l$ 已经隐含了新增因子的分量下标 $l$，与 \eqref{eq:ch05-复合一阶}\eqref{eq:ch05-复合二阶} 的本意一致；故这只是记号缺失，结论不受影响。）

### 17. `section-03.tex` 第 1940 行（Step 5）—— 用了命题没有的假设「$B$ 是球」

**原文**：
> 由于 $B$ 是球，$\partial B$ 为 $C^{\infty}$，由直到边界光滑的函数整体逼近定理，存在 $u_m\in C^{\infty}(\overline{B})$，使得 $\|u_m-u\|_{W^{k,p}(B)}\to0$。

**问题**：命题的假设只有「$W,B\subseteq\mathbb{R}^n$ 为**有界开集**」，没有说 $B$ 是球（也没有 $\partial B\in C^1$）。
而「$C^{\infty}(\overline{B})$ 在 $W^{k,p}(B)$ 中稠密」对有界开集一般不真：取 $n=1$、$B=(-1,0)\cup(0,1)$、$u=1_{(-1,0)}$，
则 $u\in W^{k,p}(B)$（两个连通分支上都是常数），但任何 $f\in C^{\infty}(\overline{B})$ 若在 $L^p(B)$ 中接近 $u$，
必须在 $x=0$ 两侧完成 $\approx1\to\approx0$ 的过渡，于是 $\|f-u\|_{W^{1,p}(B)}\ge c>0$（$c$ 与 $u$ 无关）。
所以按字面，Step 5 用到了比命题更强的假设，证明有缺口。

**修正**（结论仍真）：把「$C^{\infty}(\overline{B})$ 逼近」换成「在 $B$ 内光滑、各阶导数在 $L^p(B)$ 中收敛」的逼近
（Evans 定理 2 本身对任意开集成立；项目里即 `Approximation.exists_contDiffOn_approx_memWkp`）。Step 4 的逐点估计与换元估计都只在 $B$ 内部进行，换成这种逼近不影响论证。


---

## §5.7 紧性（情形 (2)）

### 18. section-07.tex 第 278–281 行（情形 (2)）—— p' 的取法要求 1 < n，n = 1 时区间为空

**原文**：固定 1 ≤ q < ∞，选取 p' 满足 max{1, nq/(n+q)} < p' < n。

**问题**：定理只假设 n ∈ ℕ、U ⊂ ℝⁿ 有界开。当 n = 1 时区间 max{1, q/(1+q)} < p' < 1 为空
（左端 ≥ 1、右端 < 1），取不到这样的 p'；而情形 (2) 在 n = 1 时并非空命题
（此时 p = n = 1，要证 W^{1,1}(U) ⊂⊂ L^q(U)，1 ≤ q < ∞）。故该证明只覆盖 n ≥ 2。
这是**证明不完整**（结论对 n = 1 仍真：一维时 u 有绝对连续代表元，
|u(x)-u(y)| ≤ ∫_I |u'| 给出一致 Lipschitz 界，Arzelà–Ascoli 给出紧性）。

**修正**（结论不变）：n = 1 单独用一维绝对连续代表元 + Arzelà–Ascoli 处理，
或把该情形陈述为 n ≥ 2。本项目的形式化按最小修正在情形 (2) 加了假设 2 ≤ n。

### 19. `section-03.tex` 第 1574 行 —— 「$u$ 的任意阶导数在 $\overline U$ 上一致连续」无从谈起

**原文**：
> …并记 $u_m:=v^{(\delta_m)}|_{\overline U}$，再由 $U$ 有界知 $u$ 的任意阶导数在 $\overline U$ 上都一致连续，故 $u_m\in C^\infty(\overline U)$。

**问题**：两处。

其一，$u$ 只是 $W^{k,p}(U)$ 的元素，没有经典导数，「任意阶导数在 $\overline U$ 上一致连续」无从谈起（若指 $u_m$，则把 $u$ 与 $u_m$ 混用了）。

其二，即便指 $u_m$，逐阶导数在 $\overline U$ 上一致连续也推不出 $u_m\in C^\infty(\overline U)$ —— 后者要求 $u_m$ 在 $\overline U$ 的某个**邻域**上光滑，这比一致连续强得多。

**修正**：只需一句 —— $v^{(\delta_m)}\in C_c^\infty(\mathbb R^n)$，故它在整个 $\mathbb R^n$ 上光滑，限制到 $\overline U$ 即得 $u_m\in C^\infty(\overline U)$。关于一致连续的那半句可以整段删去。

---

## §5.7 Rellich 的 $q$ 范围反例

### 20. `section-07.tex` 第 381–403 行 —— $\lvert\nabla u\rvert\le Cr^{-3/2}$ 把 $x=0$ 包含在内

**问题**：$u$ 在 $0$ 附近就是 $\lvert x\rvert^{-1/2}$，在 $0$ 处不可微（梯度无界），该逐点估计只能对 $x\ne0$（或几乎处处）成立。

**修正**：写成「对 $x\ne0$，$\lvert\nabla u(x)\rvert\le Cr^{-3/2}$」或「几乎处处」。

### 21. `section-07.tex` 第 381–403 行 —— 「故 $u\in W^{1,1}(U)$」跳了一步

**问题**：仅有 $u$ 与经典梯度可积，推不出弱可微；需要论证。

**修正**：在环域 $\{\varepsilon<\lvert x\rvert<1\}$ 上分部积分并证明内边界项消失 —— 此处 $\alpha=1/2$，边界项为 $O(\varepsilon^{\,n-1-\alpha})=O(\sqrt\varepsilon)\to0$，故 $u\in W^{1,1}(U)$。结论为真，笔记未写此论证。

---

## §5.4 片状 $W^{k,p}$ 引理

### 22. `section-04.tex` 第 1617–1622 行 —— 一个负号笔误

**原文**：令 $\varepsilon\to0^+$ 时把两个收敛式列为
$$\int_{B^+}\theta_\varepsilon f\,D_n\varphi\to\int_{B^+}f\,D_n\varphi,\qquad
\int_{B^+}\theta_\varepsilon\varphi\,D_nf\to-\int_{B^+}\varphi\,D_nf .$$

**问题**：第二式多了一个负号。紧接着的 `eq:ch05-片状法向+` 写的是
$$\int_{B^+}f\,D_n\varphi=-\int_{B^+}D_nf\,\varphi-\int_{B^0}f\varphi,$$
可见该项极限应为 $+\int_{B^+}\varphi\,D_nf$。

属显示层笔误，不是论证错误，最终结论不受影响。

---

## §5.5 Step 7 的归纳

### 23. `section-05.tex` 第 650 行 —— 缺「弱导数可交换 + 迹相容」一条引理

**原文**：
> 对每个 $i\in\{1,\cdots,n\}$，$D_iv\in X_{m-1}$（因为 $v$ 是 $C^m_c(\overline{\mathbb R^n_+})$ 中函数的极限，故 $D_iv$ 是这些函数的 $D_i$ 导数的极限），…且 $T_{m-1}^+(D_iv)=0$（因为 $T_{m-1}^+(D_iv)$ 的各分量是 $D^{\alpha+e_i}v$ 在边界上的迹）。

**问题**：证明跳步。

- $D_iv\in X_{m-1}$ 要求 $D^\alpha(D_iv)=D^{\alpha+e_i}v$ 对 $\lvert\alpha\rvert\le m-1$ 成立，即**弱导数可交换**；
- $T_{m-1}^+(D_iv)=0$ 也把 $T_{m-1}^+$ 的第 $\alpha$ 个分量等同于 $T_m^+v$ 的第 $\alpha+e_i$ 个分量，需要**迹的相容性**。

笔记全文没有证明这两点，而它们按字面都不是直接的（需对支集在 $\mathbb R^n_+$ 内的试验函数分部积分两次）。必须补一条引理。

**修正**：补「弱导数可交换」与「$T_m^\pm$ 的各分量相容」两条引理，再作 $m$ 的归纳。结论仍真。

---

## §5.6 一般 Sobolev 不等式

### 24. `section-06.tex` 第 977 行 —— $p=\infty$ 分支引错了定理

**原文**：
> 当 (ii) 中 $p=\infty$ 时，结论就是 Morrey 不等式中 $p=\infty$ 的情形，显然成立。

**问题**：证明跳步，且所引定理不够。

$p=\infty$ 时 $n/p=0$ 是整数，故 $\gamma$ 可取任一 $(0,1)$，结论是 $u\in C^{k-1,\gamma}(\overline U)$；而 $k>n/p=0$ 只给出 $k\ge1$。

Morrey 不等式的 $p=\infty$ 情形只给出 $u\in C^{0,1}$，即只有 $k=1$ 的情形成立；$k\ge2$ 时结论涉及 $u$ 的 $1,\dots,k-1$ 阶导数的 Hölder 连续性，Morrey 不等式对此没有任何信息。

**修正**：改用 §5.4 的 `corollary:ch05-Wkinfty代表元`（$W^{k,\infty}$ 有 $C^{k-1,1}$ 代表元且范数被控制），再用 $C^{k-1,1}\subseteq C^{k-1,\gamma}$。该结论在笔记中确有证明，只是此处引错定理。

---

## §5.6 的 $n=1$ 分支（极小跳步，未单列条目）

`section-06.tex` 第 228 行：由 $\widetilde u'\in L^1$ 直接写 $\lim_{y\to+\infty}\widetilde u=\lim_{x\to-\infty}\widetilde u=0$。所引 AC 函数命题只保证两极限**存在**，等于 $0$ 还需用 $u\in L^1(\mathbb R)$（$W^{1,1}$ 的一部分）。结论为真，仅缺一句。

### 25. `section-05.tex` 第 650 行 —— 「$\operatorname{spt}(D_iv)\subset\subset\overline{\mathbb R^n_+}$」对 a.e. 等价类没有意义

**原文**：
> 对每个 $i\in\{1,\cdots,n\}$，$D_iv\in X_{m-1}$（……），$\operatorname{spt}(D_iv)\subset\subset\overline{\mathbb{R}^n_+}$，且 $T_{m-1}^+(D_iv)=0$。

**问题**：$D_iv$ 只是 $v$ 的弱导数，按定义仅在 a.e. 意义下确定，它的**支集不是良定义的集合**。而归纳假设对 $m-1$ 的陈述要求「$\operatorname{spt}\subset\subset\overline{\mathbb R^n_+}$」这一条能真正代入 —— 对一个任取的弱导数代表元，这一条一般不成立（可在零测集上任意改动）。

**修正**（结论不变）：把 $D_iv$ 换成它在 $\operatorname{spt}v$ 外为零的那个代表元。该代表元存在：弱导数是局部的 —— $v$ 在开集 $(\operatorname{spt}v)^{\mathsf c}$ 上恒为零，故对该开集内的试验函数分部积分得 $\int D_iv\,\varphi=0$，由变分法基本引理 $D_iv=0$ a.e. 于 $(\operatorname{spt}v)^{\mathsf c}$。笔记应补这一句。

### 26. `section-03.tex` 第 1912 行（`proposition:ch05-复合Wkp` 的 Step 4）—— 理由用了命题没有的假设

**原文**：
> 因 $B$ 有界、$\Psi\in C^1$ 且 $D\Psi$ 在 $\overline B$ 上连续，所以可设 $C_M:=\sup_{y\in B}\lvert\det D\Psi(y)\rvert<\infty$。

**问题**：命题的假设只有「$B$ 有界开、$\Psi$ 在 $B$ 上 $C^k$」，**没有**「$D\Psi$ 在 $\overline B$ 上连续」。开集上连续函数的 $\sup$ 可以无穷 —— 反例 $B=(0,1)$、$\Psi(y)=1/y$ 是 $C^\infty$ 但导数无界。

**修正**（结论不变）：用命题自己给的 $M<\infty$：$\lvert\alpha\rvert=1$ 时 $\lVert D\Psi\rVert_{L^\infty(B)}\le M$，由 Hadamard 不等式 $\lvert\det D\Psi\rvert\le n!\,M^n$，故 $C_M$ 有限。

### 27. `section-04.tex` 第 2916 行附近（$p=\infty$ 分支末）—— 未验证 $E_k$ 与代表元无关

**原文**：
> 由反射公式与单位分解的线性性，$u\mapsto E_ku$ 线性；由 (HJKNAJAAAA) 知 $E_k$ 有界。

**问题**：证明跳步。该分支的 $\overline u=\sum_i\zeta_i\overline u_i$ 是对 $u$ 的**一个代表元**逐点写出的；要把 $E_k$ 看作 $W^{k,\infty}(U)$（a.e. 等价类之空间）上的算子，须先验证它**不依赖代表元**的选取。笔记未写这一步。

**修正**（结论不变）：$u$ 在零测集上改动时，$u_i'=u\circ\Phi_i$ 及其反射也只在零测集上改动 —— 因为 $\Phi_i$ 是 $C^1$ 微分同胚（局部 Lipschitz，零测集映为零测集）。

（$p<\infty$ 分支无此问题：那里 $E_k$ 定义为 $W^{k,p}$ 中的极限，自动与代表元无关。）

### 28. `section-08.tex` 第 40 行 —— Poincaré 的证明在 $n=1$、$p=1$ 时失效

**原文**：
> 由 Rellich–Kondrachov 紧性定理……

**问题**：所引定理的情形 (2)（$p=n$）的证明要求 $2\le n$（见第 18 条）；$n=1,p=1$ 时情形 (1)（$p<n$）、情形 (3)（$n<p$）都不覆盖，故该反证证明按字面推不出结论。

**修正**（结论仍真）：一维 $W^{1,1}$ 可由 ACL 代表元 + 区间估计直接给出，不必走 Rellich。属**证明不完整**，不是陈述为假。

### 29. `section-08.tex` 第 141–145 行 —— Hardy 的 Green 恒等式在球心处失效

**原文**：
> 由 Green 恒等式，对 $\bm F=\dfrac{u^2x}{\lvert x\rvert}$ 和 $g=\dfrac1{\lvert x\rvert}$ 有
> $$\int_B\bm F\cdot\nabla g=\int_{\partial B}g\,\bm F\cdot\nu\,dS-\int_Bg\,\nabla\cdot\bm F .$$

**问题**：证明跳步。$g=1/\lvert x\rvert$ 在球心 $x=0$ **无定义**，更不是 $C^1(\overline{B(0,r)})$ 上的函数，Green 恒等式的正则性前提在 $x=0$ 处失效；笔记第 176 行第二次用 Gauss–Green 之前**没有挖去球心**。

**修正**（结论为真，常数不变）：先对环域 $\{\varepsilon<\lvert x\rvert<r\}$ 用同一恒等式（内边界多出 $-\frac1\varepsilon\int_{\lvert x\rvert=\varepsilon}u^2\,dS$，面积 $\sim\omega_{n-1}\varepsilon^{n-1}$，故该项 $\sim\varepsilon^{n-2}u(0)^2\to0$ —— 此处恰用 $n\ge3$），再令 $\varepsilon\to0$。

**注意**：这与第 7 条（边界正则性 $u\in C^\infty(\overline{B})$）是**两条独立的缺口**。

**补充**（形式化时发现的更强化简）：第 141–182 行的两次 Green 恒等式合起来等价于对
$$\boldsymbol Z(x)=\Bigl(\frac1{r^2}-\frac1{\lvert x\rvert^2}\Bigr)u(x)^2x$$
用**一次**散度定理。$\boldsymbol Z$ 在 $\lvert x\rvert=r$ 上恒为零，$\operatorname{div}\boldsymbol Z$ 在 $n\ge3$ 时绝对可积；用光滑径向截断 $\psi_\delta(x)=\varphi(\lvert x\rvert^2/\delta^2)$ 把球心挖掉后，边界项为
$$\Bigl|\int\nabla\psi_\delta\cdot\boldsymbol Z\Bigr|\le C\lVert u\rVert_\infty^2\,\omega_{n-1}(2\delta)^n/\delta^2=O(\delta^{\,n-2})\to0 .$$
只用到**球的体积公式**，**不需要球面测度、不需要面积公式**。

### 30. `section-09.tex` 第 356 行 —— 用到 $E$ 在 $L^2$ 尺度（$k=0$）的算子有界性，但扩张定理只对 $k\ge1$ 陈述

**原文**：
> …并注意 $E$ 是从 $L^2(U)$ 到 $L^2(V)$ 的有界线性算子，即得。

**问题**：证明跳步。这句要用 $E$ 在 **$L^2$ 尺度（$k=0$）** 的算子有界性；而 §5.4 `theorem:ch05-扩张定理`（第 2509–2520 行）只对 **$k\ge1$** 陈述 $E_k:W^{k,p}(U)\to W^{k,p}(\mathbb R^n)$，其估计 (iii) 与第 2916 行「由 (HJKNAJAAAA) 式知 $E_k$ 有界」都只覆盖 $k\ge1$。

$k=0$ 需回到构造公式单独验证：反射项把法向体积放大 $(j+1)$ 倍，截断、复合、单位分解都是 $L^2$ 有界的，故结论为真，但笔记未写这一步。

### 31. `section-09.tex` 第 352–356 行 —— 一句压缩了三个独立论断

**原文**：
> 此外 $\overline u'\in L^2(0,T;L^2(V))$，并有估计 $\lVert\overline u'\rVert_{L^2(0,T;L^2(V))}\le C\lVert u'\rVert_{L^2(0,T;L^2(U))}$。这只要考虑 $t$ 变量中的差商，回忆差商中的方法，并注意 $E$ 是从 $L^2(U)$ 到 $L^2(V)$ 的有界线性算子，即得。

**问题**：证明跳步。这一句压缩了三个独立论断：

1. **缺一条通用引理**：「$W^{1,2}(0,T;X)$ 的时间弱导数 $=$ 时间差商的 $L^1$ 极限」。两个方向都要证：
   - *差商收敛 ⟹ 弱导数*：对 $\varphi\in C_c^\infty(0,T)$ 作平移分部积分。**笔记未提的细节**：检验函数只要求支集含于开区间，故 $\varphi(0)=\varphi(T)=0$ 但 $\varphi$ 在端点邻域内可以非零；除以 $h$ 后出现的两个 $O(h)$ 边界项（位于 $(0,h)$、$(T-h,T)$）不能靠「支集离开端点」消掉，必须用 $\lVert\varphi(s)\rVert\le\lVert\varphi'\rVert_\infty\lvert s\rvert$ 才能消。Evans 在 §5.4 的差商引理里检验函数是支集紧离端点的，此处不能照搬。
   - *弱导数 ⟹ 差商收敛*：由抽象微积分 $\mathrm{ut}(t+h)-\mathrm{ut}(t)=\int_t^{t+h}v$，差商是 $v$ 的平均值，Jensen 归结为 $\int_0^T\lVert v(t+s)-v(t)\rVert\,dt\to0$，即 $L^1$ 函数在平移下的连续性。**笔记同样未提**。
2. **$E$ 在 $L^2$ 等价类上的良定义性**：$u'$ 只在 a.e. 意义下有定义，而 $E$ 是逐点公式；要写 $\overline u'=E(u')$ 必须先知 $E$ 把可测函数送成可测函数。Evans 只说「$E$ 是 $L^2(U)\to L^2(V)$ 的有界线性算子」，把可测性一并跳过了。
3. **$V\supset\overline U$ 的方向问题** —— 见第 3 条，不重复计。

### 32. `section-09.tex` 第 358 行（定理 4 的 `Step 2`）—— 「暂时设 $\overline u$ 光滑」不可实现

**原文**：
> 暂时设 $\overline u$ 光滑。我们计算
> $$\Bigl|\frac{d}{dt}\Bigl(\int_V\lvert D\overline u\rvert^2\,dx\Bigr)\Bigr|=2\Bigl|\int_VD\overline u\cdot D\overline u'\,dx\Bigr|=2\Bigl|\int_V\Delta\overline u\,\overline u'\,dx\Bigr|\le C\bigl(\lVert\overline u\rVert^2_{H^2(V)}+\lVert\overline u'\rVert^2_{L^2(V)}\bigr).$$

**问题**：证明跳步，且这一步**不可实现**。$\overline u=Eu$ 的构造只把各阶单侧导数匹配到 $C^{m+1}$（$m=0$ 时只到 $C^1$），$u$ 再光滑也**不会让 $\overline u$ 跨界面变光滑**，故「$\Delta\overline u$ 逐点存在」不能靠加强 $u$ 得到。

**修正**（结论与常数都不变）：该步真正需要的是在 $\overline u\in H^2(V)$ 上的**弱**分部积分 —— 两条恒等式在弱意义下成立。

**但仅「弱分部积分」仍不够**（见第 34 条）：弱分部积分只给出**逐时刻 a.e.** 的恒等式；要对 $t$ 积分还需要 $f(t):=\int_V\lvert D\overline u(t)\rvert^2$ 的**绝对连续性**，而「a.e. 导数属于 $L^1$」并不蕴含绝对连续（Cantor 函数即反例）。完整补法见第 34 条。

### 33. `section-09.tex` 第 372–376 行（定理 4 的 `Step 3`）—— 只证了 (ii)，未证 (i)

**原文**：
> 在 $m\ge1$ 的一般情形，取 $\alpha$ 为阶 $\lvert\alpha\rvert\le m$ 的多重指标，令 $v:=D^\alpha u$。……我们把估计 (H1) 应用于 $v$……并对所有 $\lvert\alpha\rvert\le m$ 求和，即导出估计 (ii)。

**问题**：证明跳步。定理的 (i) 是 $u\in C([0,T];H^{m+1}(U))$，而 Step 3 只导出 (ii)（极大值估计）。对 $m\ge1$，**(i) 不能由 (ii) 推出** —— 有界不蕴含连续。Step 2 末句也只给出 $m=0$ 的 $C([0,T];H^1(U))$。

**修正**：把 $m=0$ 的连续性结论**逐个**用于 $v=D^\alpha u$（$\lvert\alpha\rvert\le m$），取**有限个**零测集之并（$\alpha$ 只有有限多个），并验证重新定义后 $u$ 的各阶空间弱导数恰为这些连续代表元。

### 34. `section-09.tex` 第 358–370 行（定理 4 的 `Step 2`）—— 积分形式的能量恒等式需要 $t$ 方向的磨光

**问题**：弱分部积分只给出**逐时刻 a.e.** 的
$$2\int_VD\overline u\cdot D\overline u'=-2\int_V\Delta\overline u\,\overline u' .$$
而要对 $t$ 从 $t_0$ 积到 $t$，需要 $f(t):=\int_V\lvert D\overline u(t)\rvert^2$ 的**绝对连续性** —— 「a.e. 导数等于一个 $L^1$ 函数」**并不蕴含**绝对连续（Cantor 函数即反例）。

**修正**（结论与常数不变）：对 **$t$** 磨光 $\overline u_\varepsilon:=\eta_\varepsilon*_t\overline u$（此时 $t\mapsto D\overline u_\varepsilon(t)$ 是 $C^1(H^1(V))$，恒等式严格成立），积分后令 $\varepsilon\to0$（用 $\overline u_\varepsilon\to\overline u$ 于 $L^2(0,T;H^2)$、$\overline u_\varepsilon'\to\overline u'$ 于 $L^2(0,T;L^2)$）得
$$\lVert D\overline u(t)\rVert^2-\lVert D\overline u(t_0)\rVert^2=-2\int_{t_0}^t\int_V\Delta\overline u\,\overline u',$$
（**注意**：右端**不能**写成 $2\int_{t_0}^t\int_VD\overline u\cdot D\overline u'$ —— 由第 37 条，$D\overline u'$ 一般不存在。$\partial_i$ 必须搬到属于 $H^2$ 的 $\overline u$ 一侧。）
再取 $t_0$。

**要点**：笔记末句「若 $u$ 不光滑，如前用 $u_\varepsilon=\eta_\varepsilon*u$ 逼近」**不是可省的兜底，而是这一步的实质部分**。

另一条同样有效的补法：对三元组 $H^2\subset H^1\subset(H^2)^*$ 用抽象微积分。

### 35. `section-09.tex` 第 358–376 行（定理 4 的 Step 2、Step 3）—— 「空间弱导数与时间弱导数交换」未提

**原文**：
> Step 2：$\dfrac{d}{dt}\displaystyle\int_V\lvert D\overline u\rvert^2=2\displaystyle\int_VD\overline u\cdot D\overline u'$；
> Step 3：「令 $v:=D^\alpha u$……则 $v'\in L^2(0,T;L^2(U))$。」

**问题**：证明跳步（独立于第 32–34 条的第 4 条事实）。这两处都把 $D^\alpha\overline u'$ 当成 $D^\alpha\overline u$ 的时间弱导数、把 $D^\alpha u'$ 当成 $D^\alpha u$ 的时间弱导数。

**为什么不能省**：由 $\overline u\in L^2(0,T;H^{m+2})$、$\overline u'\in L^2(0,T;L^2)$ 只得到「对 a.e. $t$，$D^\alpha\overline u(t)$ 是 $\overline u(t)$ 的空间弱导数」。要把 $t\mapsto D^\alpha\overline u(t)$ 的**时间**弱导数认作 $D^\alpha\overline u'$，必须对二元试验函数 $\varphi(t)\psi(x)$ 作**二维分部积分**（先 $x$ 后 $t$），再用 $C_c^\infty(\mathbb R^n)$ 在 $L^2$ 中稠密把恒等式延拓到整个 $L^2$。

第 34 条的补法本身也用到它：磨光后声称 $t\mapsto D\overline u_\varepsilon(t)\in C^1(H^1)$，靠的正是 $D$ 与 $t$-卷积交换。

**修正**：补「空间与时间弱导数交换」这一条引理。

### 36. `section-09.tex` 第 348 行（定理 4 的 Step 1）—— $\overline u\in L^2(0,T;H^2(V))$ 的可测性未验证

**问题**：证明跳步（较次要）。§5.4 只给逐时刻估计 $\lVert\overline u(t)\rVert_{H^2}\le C\lVert u(t)\rVert_{H^2}$；而 Bochner 归属还需要 $t\mapsto\lVert\overline u(t)\rVert_{H^2}$ 可测（严格说 $t\mapsto\overline u(t)$ 强可测），笔记未提。

**修正**：由 $E$ 在 $H^2$ 上的有界线性 + 「强可测 ⟹ 范数可测」即得，不需要 §5.4 之外的任何输入。

### 37. §5.9 需要「空间与时间弱导数交换」时，必须区分**配对层**与 **$L^2$ 层**

**这是第 35 条的补充与修正**（第 35 条把它当成一条 $L^2$ 层面的引理，那是错误的）。

**$L^2$ 层面的陈述假设不足**：若 $w\in L^2(0,T;H^k(V))$、$w'\in L^2(0,T;L^2(V))$ 是时间弱导数，则「$t\mapsto D^\alpha w(t)$ 的时间弱导数是 $D^\alpha w'$」**未必有意义** —— $w'\in L^2(0,T;L^2)$ 不蕴含 $w'\in L^2(0,T;H^k)$，$D^\alpha w'$ 可能根本不存在。

**反例**：取 $L^2$ 中相互正交的 $f_k$，$\lVert f_k\rVert=1$、$\lVert Df_k\rVert=2^{k/2}$、$\lVert f_k\rVert_{H^2}=2^k$（可行：$\lVert Df\rVert^2=\lvert\langle\Delta f,f\rangle\rvert\le\lVert f\rVert\lVert\Delta f\rVert$）；取 $c_k$ 为宽度 $4^{-k}$、峰值 $\sqrt{2^{-k}4^{-k}}$、支集两两不交的磨光脉冲，令 $w(t)=\sum_kc_k(t)f_k$。则
$$\int_0^T\lVert w\rVert^2_{H^2}=\sum_k2^{-3k}<\infty,\qquad\int_0^T\lVert w'\rVert^2_{L^2}=\sum_k2^{-k}<\infty,$$
但 $\int_0^T\lVert w'\rVert^2_{H^1}=\sum_k2^{-k}\cdot2^k=\infty$。此时 $Dw'$ 不是 $L^2$ 函数。

**对笔记的影响**（两处不同）：

- **Step 2（$m=0$）不能用**这条引理。那里只有 $\overline u'\in L^2(0,T;L^2)$，$D\overline u'$ 一般不存在，故
  $$2\int_VD\overline u\cdot D\overline u'=2\int_V\Delta\overline u\,\overline u'$$
  **中间那一步不能按字面理解**。正确说法是：$t\mapsto\lVert D\overline u\rVert^2$ 的导数在**配对层**等于 $2\langle D\overline u,(D\overline u)'\rangle$，而 $\langle(\partial_i\overline u)',\psi\rangle=-\langle\overline u',\partial_i\psi\rangle$，再把 $\partial_i$ 从 $\overline u'$ 移到已属于 $H^2$ 的 $\overline u$ 上，才得 $-2\langle\Delta\overline u,\overline u'\rangle$。
- **Step 3 可以**用：那里 $u'\in L^2(0,T;H^m)$、$\lvert\alpha\rvert\le m$，$D^\alpha u'$ 确实存在。

**结论**：「空间与时间弱导数交换」在 $m=0$ 这一层只能在**配对层**使用，不能作为 $L^2$ 层面的引理。

### 38. `section-04.tex` 第 2495–2498 行（`lemma:ch05-边界拉直覆盖` 的 Step 5，$K=\varnothing$ 分支）—— 由 $U\subseteq\bigcup W_i$ 推 $\overline U\subseteq\bigcup W_i$ 不成立

**原文**：
> 此时 $U\subseteq\bigcup_{i=1}^NW_i$，故 $\overline U\subseteq\bigcup_{i=1}^NW_i\subseteq\bigcup_{i=0}^NW_i$。

**问题**：证明跳步（理由不充分，结论仍真）。开集之并一般**不是闭集**，$U\subseteq\bigcup W_i$ 推不出 $\overline U\subseteq\bigcup W_i$。

**反例**：$U=(0,1)$、$W_1=(-1,1)$。则 $U\subseteq W_1$，但 $0,1\in\overline U$ 而不在 $W_1$ 内。

**修正**：必须同时用同一覆盖已给出的 $\partial U\subseteq\bigcup_{i=1}^NW_i$，由 $\overline U=U\cup\partial U$ 才能得结论 —— 补一句即可。

### 39. `section-09.tex` 第 362 行 —— 弱分部积分的第二因子不是试验函数，笔记未交代

**原文**：
> $=2\Bigl|\displaystyle\int_V\Delta\overline u\,\overline u'\,dx\Bigr|$，并注「分部积分时没有边界项，因为延拓 $\overline u=Eu$ 在 $V$ 中有紧支集」。

**问题**：证明跳步（结论与常数不变）。弱分部积分 $\int\partial_if\,\partial_ig=-\int\partial_i^2f\,g$ 按定义只对**试验函数** $g\in C_c^\infty$ 成立；这一步的第二因子 $g=\overline u'(t)$（磨光后为 $\overline u_\varepsilon'(t)$）只属于 $H^1$，**不是**试验函数。笔记只交代了边界项消失，没有交代第二因子的正则性。

**修正**：先用 $C_c^\infty$ 在**紧支撑** $W^{1,2}(\mathbb R^n)$ 中的稠密性把 $g$ 换成试验函数列并逐项分部积分，再取 $L^2$ 极限。只需 $f\in H^2$、$g\in H^1$ 且 $g$ 紧支撑（应用里 $\overline u=Eu$ 紧支撑，故满足）。

### 40. `section-08.tex` 第 230–235 行 —— Fatou 收尾跳了一步

**原文**：
> 可取 $u_m\in C^\infty(\overline{B(0,r)})$ 使 $u_m\to u$ 于 $H^1$。对每个 $u_m$ 上述不等式成立，**由 Fatou 引理得** $\displaystyle\int\frac{u^2}{\lvert x\rvert^2}\le\varliminf\int\frac{u_m^2}{\lvert x\rvert^2}\le\cdots$

**问题**：说明跳步（结论不变）。由 $H^1$ 收敛只得到 $L^2$ 收敛，**整列不一定 a.e. 收敛**，而 Fatou 引理要求所用序列 a.e. 收敛。

**修正**：取子列 $u_{m_k}\to u$ a.e.，对该子列用 Fatou；右端沿子列仍收敛到 $4\int(\lvert Du\rvert^2+Cu^2/r^2)$（整列极限存在），故结论不变。

---

## 极小表述问题（第 219 行，非错误）

$\lambda=\varepsilon(n-2-\varepsilon)$ 是 $\varepsilon$ 的**二次**函数（笔记原文写「二元函数」）。「$\lambda$ 最大只可取 $1/4$」只在对一切 $n\ge3$ 用同一常数时成立（固定 $n$ 可取到 $(n-2)^2/4$，对应 $C=n/(n-2)$）。定理陈述的常数对应 $\lambda=1/4$，不受影响。

### 41. 第 34 条的「磨光」修正本身仍缺一步 —— 端点处的时间导数不等于磨光后的 $\overline u'$

**第 34 条**的修正是：「对 $t$ 磨光 $\overline u_\varepsilon=\eta_\varepsilon*_t\overline u$，此时 $t\mapsto D\overline u_\varepsilon(t)$ 使恒等式严格成立，积分后令 $\varepsilon\to0$」。

**这一步按字面不成立**：$\eta_\varepsilon*_t$ 在 $[0,T]$ 上的时间导数等于 $\eta_\varepsilon*_t\overline u'$ 只在 $\varepsilon<t<T-\varepsilon$ 上成立。零延拓在 $t=0,T$ 处的跳跃贡献非零：
$$\bigl(\eta_\varepsilon*_t\overline u_{\text{ext}}\bigr)'(t)=\int\eta_\varepsilon'(t-s)\overline u_{\text{ext}}(s)\,ds\ne\bigl(\eta_\varepsilon*_t\overline u'\bigr)(t)\quad(0<t<\varepsilon).$$

**反例**：$T=1$、$\overline u(t,x)\equiv\chi(x)$（在 $t$ 上常值，$\overline u'\equiv0$）。则 $(\eta_\varepsilon*_t\overline u_{\text{ext}})'(t)=\chi\cdot\eta_\varepsilon(t)\ne0$ 于 $(0,\varepsilon)$，与 $\eta_\varepsilon*_t\overline u'\equiv0$ 不符。

**补救两条（缺一不可）**：
1. 把核在端点处压掉 —— 只在 $[\varepsilon,T-\varepsilon]$ 上做，再令 $\varepsilon\to0$ 用所得绝对连续代表元的连续性取端点；
2. 把 $\overline u$ 向区间外作**常值延拓**使跳跃抵消 —— 但这需要端点值 $\overline u(0),\overline u(T)$，而那正是要证的 (i)，**按字面循环**。

第 2 条正是「含常值平移处理」一项的实际难点，第 34 条未提。

### 42. `section-09.tex` 定理 4 的 `Step 2` 末句 —— 磨光的端点 $L^2$ 界不一致

**原文**：
> 若 $u$ 不光滑，如前用 $u_\varepsilon:=\eta_\varepsilon*u$ 逼近，我们得到同一估计。

**问题**：证明跳步。对 $t$ 磨光后，$u_\varepsilon'=\eta_\varepsilon'*u$ 的空间导数 $\partial_iu_\varepsilon'=\eta_\varepsilon'*\partial_iu$ 在端点 $t=0,T$ 附近**没有一致的 $L^2$ 界**。零延拓在 $t=0$ 处一般有跳跃：取 $u(t,x)=a(t)\psi(x)$，$a\in C^\infty$、$a(0)\ne0$、$\psi\in C_c^\infty$，则对 $t\in(0,\varepsilon)$ 有 $\partial_iu_\varepsilon'(t)\approx a(0)\eta_\varepsilon(t)\partial_i\psi$，故
$$\lVert\partial_iu_\varepsilon'\rVert_{L^2(0,\varepsilon)}\sim\lvert a(0)\rvert\,\lVert\partial_i\psi\rVert_{L^2}\,\varepsilon^{-1/2}\to\infty .$$

因此逐 $\varepsilon$ 的能量恒等式不能直接对一般检验函数 $\varphi\in C_c^\infty(0,T)$ 取 $\varepsilon\to0$。

**修正**：先在支集离 $\{0,T\}$ 有正距离的 $\varphi$ 上取极限，再对一般 $\varphi$ 用截断 $\psi_\delta\to1$ 令 $\delta\to0$（边界项靠 $\varphi(0)=\varphi(T)=0$ 与 $\int\lvert\Phi_0\rvert\to0$ 控制）。

### 43. `section-05.tex` 第 694–696 行（Step 8）—— $u_{i,j}$ 的光滑性推不出来

**原文**：
> 令 $u_{i,j}:=v_{i,j}\circ\Phi_i$，则 $u_{i,j}\in C^\infty_c(U\cap W_i)\subseteq C^\infty_c(U)$。

**问题**：证明跳步。第 694 行之前只证了 $v_{i,j}\in C^\infty_c(B_i^+)$，而第 107 行（Step 2）明确写的是「$C^k$ 微分同胚 $\Phi_i:W_i\to B(0,r_i)$」，即 $\Phi_i$ 只有 $C^k$ 正则性。$C^\infty$ 函数与 $C^k$ 映射复合只有 $C^k$ 正则性，故 $u_{i,j}\in C^k_c(U\cap W_i)$，**不是**右端声称的 $C^\infty_c$。第 696、698 行随后用 $u_{i,j}\in C^\infty_c(U)$ 去逼近 $\zeta_iu\in W^{k,p}_0(U)$，这一步因之缺一个理由。

**修正**（结论不变）：$C^\infty_c$ 在 $C^k_c(U\cap W_i)$ 中按 $W^{k,p}$ 半范数稠密（磨光：$u_{i,j}$ 紧支撑于开集 $U\cap W_i$ 内，取磨光半径小于 $\operatorname{dist}(\operatorname{spt}u_{i,j},\partial(U\cap W_i))$ 即得 $u_{i,j,\varepsilon}\in C^\infty_c(U\cap W_i)$ 且 $u_{i,j,\varepsilon}\to u_{i,j}$ 于 $W^{k,p}$）。用 $u_{i,j,\varepsilon}$ 替代 $u_{i,j}$，其余推理逐字不变。

### 44. `section-03.tex` 第 1973–1981 行（`proposition:ch05-复合Wkp` 的 Step 7）与 `section-04.tex` 第 2133–2140 行（`lemma:ch05-高阶反射` 的 Step 5）—— 取本性上确界时缺「逆映射把零测集映为零测集」

**原文**（Step 7）：
> 由 Step 5–6（取 $p=2$），$u\circ\Phi\in W^{k,2}(W)$，且对每个 $\lvert\alpha\rvert\le k$，$D^\alpha(u\circ\Phi)$ 几乎处处等于 `eq:ch05-复合显式` 的右端。由 `eq:ch05-复合逐点` 式，得
> $$\lvert D^\alpha(u\circ\Phi)(x)\rvert\le C_\alpha\sum_{1\le\lvert\beta\rvert\le\lvert\alpha\rvert}\lVert D^\beta u\rVert_{L^\infty(B)},\qquad\text{a.e. }x\in W.$$

**问题**：证明跳步（结论不变）。把逐点式
$$\lvert D^\alpha(u\circ\Phi)(x)\rvert\le C_\alpha\sum_{1\le\lvert\beta\rvert\le\lvert\alpha\rvert}\lvert(D^\beta u)(\Phi(x))\rvert$$
与「$\lvert D^\beta u(y)\rvert\le\lVert D^\beta u\rVert_{L^\infty(B)}$ 对 a.e. $y\in B$」结合，**直接得到的是**
$$\lvert D^\alpha(u\circ\Phi)(x)\rvert\le C_\alpha\sum_{1\le\lvert\beta\rvert\le\lvert\alpha\rvert}\lVert D^\beta u\rVert_{L^\infty(B)}\qquad\text{a.e. }x\in\Phi^{-1}(N),$$
其中 $N\subset B$ 是零测集。要换成 a.e. $x\in W$，必须另有「**$\Phi^{-1}$ 把零测集映为零测集**」。这一步不能从已有陈述形式推出：一般可测双射会把零测集映到正测集，此时上式只在 $\Phi^{-1}(N)$ 上成立，而 $W\setminus\Phi^{-1}(N)$ 可能是正测集。

即：$W^{k,\infty}$ 在 $C^1$ 微分同胚下的复合不变性，依赖于 $\Phi^{-1}$ 的（局部）Lipschitz 性，而非仅来自逐点链式法则。

$p<\infty$ 时该问题被掩盖：Step 4 的换元公式 $\int_Wg(\Phi x)\lvert\det D\Phi(x)\rvert\,dx=\int_Bg(y)\,dy$ 是直接对积分换元，零测集无需另作处理；$p=\infty$ 论证从积分改为本性上确界，性质随之变化。

`Step 5`（$p=\infty$ 的反射）同理：对
$$D^\alpha\overline u(x)=\sum_{j=1}^{k+1}c_j\Bigl(-\frac1j\Bigr)^{\alpha_n}D^\alpha u\Bigl(x',-\frac{x_n}{j}\Bigr),\qquad x\in B^-,$$
取本性上确界时，需要对仿射映射 $x\mapsto(x',-x_n/j)$（$\lvert\det\rvert=1/j\ne0$）补同一句话。

**修正**（一句话）：取 $g=\mathbf 1_N$ 代入上述变量替换公式，得 $\int_{\Phi^{-1}(N)}\lvert\det D\Phi\rvert=0$；由 $\Phi$ 为微分同胚知 $\lvert\det D\Phi\rvert>0$ 处处成立，故 $\Phi^{-1}(N)$ 零测。


### 45. `section-05.tex` 第 10–49 行（`theorem:ch05-零迹函数-一般`）—— 主定理的假设 $1\le p\le\infty$ 与 (3) 在 $p=\infty$ 的失效冲突

**原文（修改前）**：设 $k\ge1$，$1\le p\le\infty$，……(1)(2)……；(3) 若 $1\le p<\infty$，则 $W^{k,p}_0(U)=\{u:T_ku=0\}$。证明的 Step 9 另外证明了 $p=\infty$ 时的 (1)(2)。

**问题**：定理正文与它的 remark 自相矛盾地并列：正文的假设含 $p=\infty$，而 (3) 注明了 $1\le p<\infty$，remark 又给出 $p=\infty$ 时 (3) 失效的反例。Lean 侧的载体（`MemWkp0On ⊤` 与迹算子）只对 $p\ne\top$ 打通，于是「一个笔记环境 ↔ 一个 Lean 声明」在 $p=\infty$ 处无法满足（§2.5.2）。

**修正（已写入 LaTeX）**：
1. 主定理假设改为 $1\le p<\infty$；范数定义相应去掉 $p=\infty$ 分支；第 (3) 条不再重复写「若 $1\le p<\infty$」。
2. 原 Step 9（$p=\infty$ 时 (1)(2) 的证明）整段移入 remark，作为第 (i) 段；原 remark 的反例作为第 (ii) 段。remark 开头明确写出「$p=\infty$ 时 (1)(2) 仍成立，但 (3) 失效，故定理的假设不能放宽为 $1\le p\le\infty$」，满足 §2.5.2「把 $1\le p\le\infty$ 写成 $1\le p<\infty$ 必须说明」的要求。
3. 相应地把「由 `(1)`（取 $p=\infty$）」改为「由上段 (1) 在 $p=\infty$ 情形的结论」。

**理由（$p=\infty$ 时 (3) 确实失效）**：取 $n=1$、$U=(0,1)$、$u(x)=x^k(1-x)^k$。$u^{(j)}(0)=u^{(j)}(1)=0$（$j<k$），故 $T_ku=0$；但若 $u_m\in C^\infty_c(0,1)$ 且 $u_m\to u$ 于 $W^{k,\infty}$，则 $\|u_m^{(k)}-u^{(k)}\|_{L^\infty}\to0$，而 $u_m$ 在某个 $(0,a_m)$ 上为零，取 $x_m=\min\{a_m/2,1/m\}$ 得 $u_m^{(k)}(x_m)=0$，故 $u^{(k)}(x_m)\to0$；另一方面 $u^{(k)}(0)=k!\ne0$ 且 $u^{(k)}$ 连续，故 $u^{(k)}(x_m)\to k!$，矛盾。所以 $u\notin W^{k,\infty}_0(0,1)$，零迹刻画在 $p=\infty$ 不成立。（若 $a_m$ 不趋于 $0$，则存在 $\varepsilon>0$ 使 $a_m\ge\varepsilon$ 对无穷多个 $m$ 成立，这些 $m$ 上 $u_m^{(k)}=0$ 于 $(0,\varepsilon)$，取极限得 $u^{(k)}=0$ 于 $(0,\varepsilon)$，与 $u^{(k)}(0)=k!$ 及连续性矛盾。）

### 46. `section-06.tex` 第 452–517 行（`corollary:ch05-Poincare不等式`）—— 缺失 Lean 声明；原证明的 $q\ge n$ 分支跳了两步

**原文**：
> 若 $q\ge n$，令 $p=\frac{nq}{n+q}$。……由 Hölder 不等式，$\|Du\|_{L^p(U)}\le|U|^{1/n}\|Du\|_{L^q(U)}$。因为 $q=p^*$，由 `theorem:ch05-W1p0估计`，存在常数 $C(n,p)$，使得 $\|u\|_{L^q(U)}\le C(p,n)\|Du\|_{L^p(U)}$，$u\in W^{1,q}_0(U)$。……由于 $p=\frac{nq}{n+q}$ 只依赖于 $q,n$，常数 $C(p,n)$ 只依赖于 $q,n$。

**问题**（两处跳步）：
1. `theorem:ch05-W1p0估计` 的前提是 $u\in W^{1,p}_0(U)$，原文只有 $u\in W^{1,q}_0(U)$（$p<q$）。从 $W^{1,q}_0$ 到 $W^{1,p}_0$ 需要「指数下降」（同一逼近列在 $L^p$ 中也收敛），原文未提。
2. `theorem:ch05-W1p0估计` 的常数依赖 $U$（其陈述为「只依赖于 $p,q,n$ 与 $U$」），但推论断言 $q\ge n$ 时的常数是 $C(q,n)|U|^{1/n}$、$C(q,n)$ **与 $U$ 无关**。由上述论证只能得到 $C=C(p,n,U)$，推不出这个加强形式。

**修正（已写入 LaTeX，并给出 Lean 声明）**：把 $q\ge n$ 分支改成对逼近列用 GNS 再取极限：
GNS 的常数是显式的 $\frac{p(n-1)}{n-p}$（本笔记该定理的陈述已写出此常数，且其 remark 已指出常数与支集大小无关）；
把 $u_m\in C^\infty_c(U)$ 零延拓后逐项估计，得 $\|u_m\|_{L^q(U)}\le\frac{p(n-1)}{n-p}|U|^{1/n}\|Du_m\|_{L^q(U)}$；
再令 $m\to\infty$（$L^q$ 范数在 $L^q$ 收敛下连续）即得对 $u$ 的估计；最后用 $\frac{p(n-1)}{n-p}=\frac{q(n-1)}{n}$ 说明常数只依赖 $q,n$。
Lean 声明：`MathNote/PDE/Ch05/S06j_Poincare.lean` 的 `s06_poincareInequality`（两句合取）与 `s06_poincareSharp`（$q\ge n$ 的尖锐估计，常数 `s06PoincareSharpConst n q = q(n-1)/n`），`#print axioms` 只有三条标准公理。


---

## 审计中发现的 label 卫生与 LaTeX 同步问题（2026-12-07 全章环境审计）

以下不是数学错误，属排版/维护问题，逐条登记。

### 48. 乱码 label

`section-01.tex` 的 `eq::jiojsjiofjiodfijosdfijosdfijossjdkosfj`、
`section-03.tex` 的 `eq::JIOWJI3234823749235290850`、
`section-04.tex` 的 `NMZNINWhiuhfjknxlzzvz` 与 `曲面的单位法向量选取`
都是自动生成或乱码标签。不影响编译，但引用时可读性差，建议改为有语义的名字
（如 `eq:ch05-半范数放缩`、`eq:ch05-复合显式引用`）。

### 49. label 类型与环境不符

`section-05.tex` 的 `remark`（839–953）标成 `eq:ch05-证明-代表元估计`；
`section-07.tex` 的 `remark`（461–505）标成 `eq::rellich-counterexample-ibp`。
建议统一改用 `remark:` 前缀。

### 50. `theorem:ch05-a.e.可微` 的陈述仍未按第 10 条修正

Lean 侧已按反例改为「存在连续代表元几乎处处可微」
（`MathNote/PDE/AdditionalTopics/AdditionalTopics.lean:2553` 的 `ae_differentiable`），
但 `section-06.tex` 的陈述仍是原版「$u$ 在 $U$ 中几乎处处可微」。
第 10 条只登记了「需要代表元约定」，此处补记「LaTeX 未同步」这一事实。

### 51. Lean docstring 的 LaTeX 行号系统性漂移

* §1 在 `figure` 环境（189–202）插入后整体 +10 行：`S01_Holder.lean` 仍写
  「Banach 定理 340–468」，实际为 350–478；文件头环境表同样滞后。
* §1–§4 的 `section-XX.tex:N` 引用只覆盖到 397/487、1281/2713、1790/2013、3139/3702，
  §2–§4 后半改用 label 引用；§5–§9 完全没有行号引用。
  建议统一为 `LaTeX: label（section-XX.tex 第 A–B 行）` 并一次性重编号。

### 52. 笔记结构调整未回写全部 Lean docstring

`proposition:ch05-连续弱导数` 已从 `section-02.tex` 移入 `section-04.tex:3333`。
`S02d_ContinuousWeak.lean` 的 docstring 已注明「已从 section-02 移入该节」，
本文件第 14 条仍写「section-02.tex 第 431–437 行」（位置已过时，数学内容不受影响）。

> 全章逐环境清单与六条判定见 `MathNote/PDE/Ch05/ENV_AUDIT.md`。
