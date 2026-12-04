import MathNote.PDE.Compactness.Compactness
import MathNote.PDE.DifferenceQuotient.DifferenceQuotient
import MathNote.PDE.DifferenceQuotient.DqwFinal

/-!
# 差商有界 ⟹ 弱导数存在（§4，`theorem:ch05-差商弱导数` 的收尾）

本文件是 `DifferenceQuotient.lean` 中 `memW1p_of_diffQuot_bounded` 的收尾处。
它被单独放在 `Compactness.lean` **之后**，原因是导入环：

`DifferenceQuotient.lean` ⟶ `Extension.lean` ⟶ `Compactness.lean`

（`Extension.lean` 依赖差商文件，`Compactness.lean` 依赖 `Extension.lean`）。
因此 `DifferenceQuotient.lean` 内部无法引用 `Compactness.fk_exists_subseq_tendsto`
（Fréchet–Kolmogorov 紧性判据）。把定理移到本文件后，该判据与差商文件中的
`integral_diffQuot_mul`、`diffQuot_tendsto_weakDeriv` 都可同时引用。

## 一、上一轮的陈述仍然是假的（本轮的结论）

上一轮把原陈述的缺陷定位为「`u` 在 `U` 之外无约束」，并加入假设
`hout : ∀ x, x ∉ U → u x = 0`。该修正**不够**：即便 `u` 在 `U` 外为零，
`HasWeakDeriv u g i`（`WeakDeriv.lean`）要求分部积分恒等式对**一切**
`φ ∈ C_c^∞(ℝⁿ)` 成立，而差商在 `Lᵖ` 上的一致界只给出 `Lᵖ(U)` 内部的信息，
对跨过 `∂U` 的试验函数毫无约束。反例（`n = 1`，`p ∈ (1,∞)`，`C = 0`）：

取 `U = (0,1)`、`u = 1_U`（即 `x ∈ (0,1)` 时 `u x = 1`，否则 `0`）。

* `MemLp u p (volume.restrict U)` 成立（`u` 在 `U` 上恒为 `1`）；
* `hout` 成立（`u` 在 `U` 外恒为 `0`）；
* 对 `x ∈ U ∩ {x | x + h ∈ U}` 有 `x, x + h ∈ (0,1)`，故 `u x = u (x+h) = 1`，
  于是 `diffQuot i h u x = 0`；所以 `eLpNorm (diffQuot i h u) p (volume.restrict …) = 0`，
  `hC` 以 `C = 0` 成立；
* 但结论不可能成立。设 `HasWeakDeriv u g i` 且
  `eLpNorm g p (volume.restrict U) ≤ ENNReal.ofReal 0`，后者迫使 `g =ᵐ 0` 于
  `volume.restrict U`。对任意试验函数 `φ`，
  `∫ u ∂_i φ = ∫_0^1 φ' = φ(1) - φ(0)`，故恒等式要求
  `∫ g φ = φ(0) - φ(1)`；由于 `g =ᵐ 0` 在 `U = (0,1)` 上，取
  `φ_m` 光滑、`φ_m(1) = 1`、`tsupport φ_m ⊆ (1 - 1/m, 1 + 1/m)`，则右端 `= -1`，
  而 `|∫ g φ_m| ≤ ∫_{ball 1 (1/m)} |g| → 0`，矛盾。

## 二、正确陈述

把结论中的「全局弱导数」换成「`U` 上按 `TestFunction U` 检验的弱导数」，
即 Evans 5.8.2 定理 (ii) 的 `u ∈ W^{1,p}(V)`（`V ⊂⊂ U`）的写法；此时
`hout` 也不再需要（试验函数已含于 `U`）。见下方
`memW1p_of_diffQuot_bounded` 的陈述。

## 三、剩余缺口：`Lᵖ` 弱紧性，而非 Fréchet–Kolmogorov

把差商的一致 `Lᵖ` 界变成弱导数，**必需的**一步是：由
`‖D^{h_k} u‖_{Lᵖ(K)} ≤ C` 抽取弱（或强）`Lᵖ` 收敛子列。这等价于
`(L^{p'})* ≃ L^p`（Riesz 表示）或 `L^p` 的自反性 / Banach–Alaoglu。
Mathlib v4.36 **没有**这些：全库无 `ReflexiveSpace`，`Mathlib/Analysis/Normed/Lp/`
下无对偶结果，`MeasureTheory.Lp` 只有 Hölder、完备性与磨光逼近。

上一轮计划的 `fk_exists_subseq_tendsto` 在这里**不能**直接用：该判据的假设
`htrans` 要求差商族在 `Lᵖ` 中有**一致的平移模**
`sup_k ‖τ_z (D^{h_k}u) - D^{h_k}u‖_{Lᵖ} → 0 (z → 0)`，而
`τ_z (D^h u) - D^h u = D^h(τ_z u - u)` 是关于 `u` 的**二阶**差商：
`D^h D^z u` 的 `Lᵖ` 范数并不被一阶差商的一致界控制（一阶差商有界的 `Lᵖ` 函数
恰是 `W^{1,p}` 函数，其二阶差商在 `1 < p < ∞` 时无一致界）。所以
`fk_exists_subseq_tendsto` 的 `htrans` 无法从 `hC` 推出。

本文件目前给出两点：

* `tendsto_integral_mul_diffQuot`：**取极限第一步**（已证）——
  `∫ u · D^h φ → ∫ u · ∂_i φ`（`φ` 光滑紧支撑、`u` 局部可积，控制收敛定理）。
  配合差商文件里已证的 `integral_diffQuot_mul`
  （`∫ u · D^h φ = -∫ D^{-h}u · φ`），把「弱导数恒等式取极限」所需的
  两半之一补齐；另一半（`∫ D^{-h}u · φ → ∫ g φ`）只差 Hölder 估计；
* `memW1p_of_diffQuot_bounded`：Evans 定理 (ii) 的正确陈述。
  **本轮（dq-72）已给出完整证明，零 `sorry`**（见 4.7 节）。
## 四、ACL 路线的评估（本轮结论）

本轮按 Evans 5.8.2 的另一条证明路径（ACL）重新评估，结论如下。

### 4.1 一维情形：ACL 路线通畅，且不需要弱紧性、不需要 Arzelà–Ascoli

关键是放弃裸差商，改用**平均差商**
`W_h t = dqwAvg v h t = ((∫ s in 0..t+h, v s) - (∫ s in 0..t, v s))/h`
（对局部可积 `v` 连续）。已证（见 `DqwAclCore.lean`）：

`W_h t - W_h s = ∫ u in s..t, D^h v u`。

由此一维 ACL 的完整路线为（每一步都无弱紧性）：

1. `∫ ‖D^h v‖^r ≤ C^r` 经 Hölder 得 `W_h` 关于 `h` 一致 `(1 - 1/r)`-Hölder、常数 `C`；
2. **limsup 组装**：`ṽ t := limsup_k W_{h_k} t`（`h_k → 0`）。由 `W_k → v` a.e.
   （Lebesgue 微分定理）与统一 Hölder 界，`ṽ` 处处有限、Hölder（常数 `C`）、且 `ṽ = v` a.e.；
   于是 `ṽ` 绝对连续。**这一步不需要弱紧性，也不需要 Arzelà–Ascoli**；
3. Fatou（沿子列）给出 `∫ ‖deriv ṽ‖^r ≤ C^r`；
4. 用 mathlib 的 AC 分部积分 `AbsolutelyContinuousOnInterval.integral_deriv_mul_eq_sub`
   于 `ṽ · ψ` 得弱导数恒等式，再用 `v =ᵐ ṽ` 换成 `v`。

### 4.2 多维情形：卡在「逐线上确界」，不是卡在弱紧性

把上述论证逐条直线（`LineIntegral.sliceAt`）使用，需要**对 a.e. 基点 `x`** 的逐线一致界
`sup_{|h|<δ} ‖D^h v_x‖_{L^r} < ∞`。而 `hC` 经 Fubini 只给出**每个固定 `h`** 的
`∫_x ‖D^h v_x‖^r ≤ C^r`。上确界与积分不可交换：对任意 `C` 存在 `L¹` 中积分 `≤ C`
一致有界的可数族 `f_h ≥ 0` 使 `sup_h f_h = +∞` a.e.（总质量固定、支集长度趋于 `0` 的峰）。
补救需要 **Hardy–Littlewood 极大函数**的 `L^r` 有界性（Mathlib v4.36 无极大函数）。
此外「逐线 limsup」组装成 `ℝⁿ` 上的可测函数还需要切片族的联合可测性论证。

**该判断在本轮已被推翻**：「逐线上确界」不需要极大函数——用「磨光 + liminf」
（`DqwSliceW1p`–`DqwLimit` 一整条链）即可得到逐线、对**一切** `k` 同时成立的 `Lᵖ` 界，
再由对角线子列与 Cauchy 判据取出 a.e. 极限。本定理现已在 4.7 节完整证出（零 `sorry`）。

### 4.3 一维情形已完整证出（本轮成果，零 `sorry`）

`sorry` 计数不变（本章仍 5 个），但**一维情形已经作为独立定理交付**：
`DqwAC.lean`（678 行，零 `sorry`）与 `DqwAC2.lean`（307 行，零 `sorry`）证明了
Evans 5.8.2 「(ii) ⟹ (i)」的一维形式

`dqw_exists_ac_of_diffQuot_bounded`：设 `v` 局部可积、`1 < p < ∞`，`h k → 0`
（`h k ≠ 0`），且 `‖D^{h_k} v‖_{Lᵖ(ℝ)} ≤ C` 对一切 `k` 成立。则存在 `F : ℝ → ℝ`，使

1. `F` 在每个 `[a,b]` 上绝对连续；
2. `F =ᵐ v`；
3. `‖F'‖_{Lᵖ} ≤ C`（`F' = deriv F`）；
4. 线段公式 `F b - F a = ∫_a^b F'`；
5. 弱导数恒等式 `∫ v ψ' = -∫ F' ψ`（`ψ` 光滑紧支撑）。

证明路线（**不需要弱紧性，也不需要极大函数**）：

* `dqw_interval_integral_abs_le`：区间积分的 Hölder 估计
  `|∫_s^t f| ≤ (∫‖f‖^r)^{1/r} |t-s|^{1/q}`（`r = p.toReal`，`q = r'`）；
* `dqwAvg_holder_bound`：平均差商 `W_k = dqwAvg v (h k)` 关于 `k` 一致 Hölder
  （常数 `C`，指数 `1/q`），由 `dqwAvg_sub` 把差换成 `∫_s^t D^{h_k}v`；
* `dqw_limsup_holder`：`F := limsup_k W_k` 逐点有限且满足同一 Hölder 界；
* `dqw_absolutelyContinuous_of_diffQuot_bounded`：`F` 绝对连续。关键一步是
  **不用极大函数**：对互不相交区间族，把端点扰动到平均差商收敛的「好点」
  （零测集之补稠密），好点对的差用 `∫_{uIoc} ‖D^{h_k}v‖` 控制；求和后由 `uIoc` 的
  互不相交性把和变成 `∫_{⋃ uIoc}`，再用集合版本的 Hölder 估计
  `dqw_set_integral_abs_le`（`∫_U ‖f‖ ≤ C |U|^{1/q}`）；
* `dqw_eLpNorm_deriv_le`：由 `F =ᵐ v`，对几乎每个 `t` 与**一切** `k` 同时有
  `v (t + h k) = F (t + h k)`（可数多个零测集的并仍零测），故
  `D^{h_k} v t = (F (t + h k) - F t)/h k → F'(t)`（`F` 绝对连续 ⟹ a.e. 可微），
  Fatou 引理给出 `‖F'‖_{Lᵖ} ≤ C`；
* 线段公式与弱导数恒等式分别由 `AbsolutelyContinuousOnInterval.integral_deriv_eq_sub`
  与 `integral_mul_deriv_eq_deriv_mul` 得到。

**多维（本定理）仍剩的精确缺口**：把上述一维定理逐条直线使用，需要**逐线**的
`sup_k ‖D^{h_k} v_x‖_{Lᵖ} < ∞`（`v_x(t) = u(x + t eᵢ)`）。`hC` 经 Fubini 只给出每个
**固定** `k` 的 `∫_x ‖D^{h_k}v_x‖^p ≤ C^p`，而 `sup_k` 不能与 `∫_x` 交换：存在 `L^p`
中积分一致有界的可数族 `F_k ≥ 0` 使 `sup_k F_k = +∞` 处处成立（总质量固定、支集长度
趋于 `0` 的峰，且峰随 `k` 移动，使每个点被无穷多次以越来越高的峰覆盖；因为 `∑_k` 的
支集测度不收敛，Borel–Cantelli 不能给出逐点一致界）。因此这一缺口（与第 4.2 节一致）
需要 Hardy–Littlewood 极大函数（`‖Mf‖_{L^p} ≤ C_p ‖f‖_{L^p}`）或 `L^p` 弱紧性 /
Riesz 表示 `(L^{p'})^* ≃ L^p`，两者在 Mathlib v4.36 中均不存在；它**不是**一维论证的
技术困难，而是多维的实质性分析输入。

### 4.4 本轮重新评估：极大函数**不**是必需的

上一节把缺口归为「逐线上确界的极大函数估计」。**该判断是错的**：
逐线一致界可以由**磨光 + liminf** 得到，不需要极大函数，也不需要弱紧性。

设 `ũ = u · 1_U`（零延拓，`MemLp ũ p volume`），`u^ε = η_ε * ũ`。

1. **磨光的差商有界**：`D^h(u^ε) = (D^h ũ)^ε`（磨光与差商交换），故由磨光的 `Lᵖ`
   压缩性 `‖D^h u^ε‖_{Lᵖ(K)} ≤ ‖D^h ũ‖_{Lᵖ(K+2ε)} ≤ C`（只要 `K + B(0,2ε) ⊆ U`
   且 `|h|` 足够小）；
2. **光滑函数的导数是差商的极限**：`u^ε` 光滑，故 `∂ᵢ u^ε x = lim_{h→0} D^h u^ε x`，
   Fatou 给出 `‖∂ᵢ u^ε‖_{Lᵖ(K)} ≤ C`（与 `ε` 无关）；这就是「磨光梯度的一致 `Lᵖ` 界」，
   即 Evans 5.8.2 证明中唯一的定量内容；
3. **逐线一致界（关键）**：令 `H_ε(y) = ∫_t |∂ᵢ u^ε (y,t)|^p dt`
   （`(y,t)` 为沿 `eᵢ` 的直线坐标），由 Fatou
   `L(y) := liminf_{ε→0} H_ε(y)` 满足 `∫_{y∈W} L ≤ C^p`，故 `L < ∞` 对 a.e. `y`。
   对每个固定 `k`，`D^{h_k}ũ_y` 是 `D^{h_k}u^ε_y` 的 `Lᵖ(dt)` 极限，而
   `‖D^{h_k}u^ε_y‖_{Lᵖ(dt)} ≤ ‖∂ᵢ u^ε_y‖_{Lᵖ(dt)} = H_ε(y)^{1/p}`（光滑函数的差商被
   导数控制，由 `D^h v(t) = (1/h)∫_t^{t+h} v'`）。于是
   `‖D^{h_k}ũ_y‖_{Lᵖ(dt)} ≤ liminf_ε H_ε(y)^{1/p} = L(y)^{1/p}`
   **对一切 `k` 同时成立**（可数交仍是零测集）。
   这正是第 4.2 节所求的「逐线上确界」——但常数是**可积函数** `L(y)^{1/p}` 而不是
   `+∞`，且 `∫ L ≤ C^p` 给出**精确常数** `C`。极大函数完全不需要。

因此**多维的实质困难不是极大函数**，而是下面这一步（本轮的新定位）。

### 4.5 剩余缺口的精确位置：逐线 AC 代表元的可测选取 / `(L^{p'})^* ≃ L^p`

由 4.4 的逐线一致界与一维定理（`DqwAC2.dqw_exists_ac_of_diffQuot_bounded` 或它的
局部化版本），对 a.e. 直线 `y` 存在 AC 代表元 `F_y`，`F_y' ∈ L^p(dt)`，
`‖F_y'‖_{Lᵖ(dt)} ≤ L(y)^{1/p}`，且有线段公式与一维弱导数恒等式。剩下要做的只是：

> 把这些 `F_y` 拼成 `ℝⁿ` 上一个**可测**函数 `g`，使 `g(y,·) = F_y'` 对 a.e. `y` 成立，
> 并对试验函数 `φ` 用 Fubini 得到 `∫ u ∂ᵢφ = -∫ g φ`。

障碍是**可测选取**：一维定理给的是存在性的 `F_y`（每个 `y` 分别取），而 Fubini 需要
`(y,t) ↦ F_y'(t)` 联合可测。可用的补救路线有三条，均尚未形式化：

* **（路线 A）把一维定理参数化**：`F` 取成显式的 `limsup_k dqwAvg(ũ_y)(h_k)`，
  它由 `ũ` 的积分表达式给出、天然联合可测；但需把 `DqwAC`/`DqwAC2` 的证明整体
  加上参数 `y` 重做（约 600 行），其中要额外证 `∀ᵐ y, ∀k, ∀s,t` 的 Hölder 界
  （可由 Fubini + 有理点稠密 + 连续性从「每个固定 `(k,s,t)` 的 a.e. `y`」升级）。
* **（路线 B）泛函表示**：定理的结论等价于「泛函 `φ ↦ ∫u∂ᵢφ`（在 `C_c^∞(U)` 上、
  按 `‖·‖_{L^{p'}}` 有界，由 4.4 的 (1)(2) 与
  `integral_diffQuot_mul` + `tendsto_integral_mul_diffQuot` 得到）由某个 `g ∈ L^p(U)`
  表示」，即 `(L^{p'}(U))^* ≃ L^p(U)` 的一个特例。Mathlib v4.36 无此结论；
  可迂回：先对开集 `V ⋐ U` 用 **L² Riesz 表示**（`p ≥ 2` 时 `L^{p'} ⊂ L²`，
  泛函在 `L²` 上有界；`p < 2` 时不行），再用截断试验函数 `|g|^{p-1}sgn g` 得
  `‖g‖_{Lᵖ} ≤ C`；`p < 2` 的情形需 `(L^q)^* ≃ L^{q'}`（`q > 2`）或符号测度的
  Radon–Nikodym（Mathlib 有 `SignedMeasure` 与 `Measure.rnDeriv`，但用其做稠密延拓
  仍是可观的工作量）。
* **（路线 C）用 `L^p(dy dt)` 完备性绕开逐点可测选取**：`γ^η := F_y' * ρ_η`（在 `t`
  方向磨光）有显式公式 `γ^η(y,t) = ∫_s ũ(y,s) ρ_η'(t-s) ds`，故联合可测；
  先证 `{γ^η}` 在 `L^p(dy dt)` 中 Cauchy（a.e. `y` 的 `t`-方向磨光收敛 + 控制收敛，
  控制函数是 `‖F_y'‖_{Lᵖ(dt)} ≤ L(y)^{1/p} ∈ L^p(dy)`），再由完备性取其极限 `g`
  并用「a.e. 收敛 + `L^p` 界 ⇒ 弱收敛」得恒等式与 `‖g‖_{Lᵖ} ≤ C`。
  这条路线仍依赖路线 A 的「a.e. `y` 的 `F_y` 存在且 `‖F_y'‖ ≤ L(y)^{1/p}`」。

**结论**：定理的定量部分（4.4 的 1、2 与逐线一致界 3）已无实质障碍；剩余的是
可测选取 / 对偶表示这一步，它与 4.2 节所说的极大函数**无关**。
### 4.6 第 4.4 节路线图的落地进度（本轮，零 sorry 的新砖）

上述 4.4 的「磨光 + liminf」路线已按依赖顺序开始落地，**已完成且编译通过**：

* DqwSliceW1p.lean：
  - sliceAt_add_vec / diffQuot_sliceAt：ℝⁿ 上的差商沿直线等于切片函数的
    dqwDQ1（把一维定理 dqw_exists_ac_of_diffQuot_bounded 用到切片上的入口）；
  - dqw_eNorm_intervalIntegral_le：‖∫_t^{t+h} v'‖ₑ ≤ ∫⁻_{Ioc t (t+h)} ‖v'‖ₑ；
  - dqw_rpow_interval_laverage_le：密度为常数 1/h 的幂平均（Jensen）；
  - dqw_jensen_diffQuot_le_pos：**路线图第 3 步的一维原型**
    ∫⁻ ‖D^h v‖ₑ ^ r ≤ ∫⁻ ‖v'‖ₑ ^ r（h > 0、
 ≥ 1，全程只用幂平均与 Tonelli，
    不需要 Lʳ 值 Minkowski 不等式）；
  - dqw_jensen_slice：其切片形式。
* DqwMollifySlice.lean：
  - integrable_molKernel_mul：磨光核与局部可积函数的乘积可积；
  - diffQuot_mollify：**路线图第 1 步** D^h(u^ε) = (D^h u)^ε；
  - eLpNorm_diffQuot_mollify_le：**路线图第 2 步** ‖D^h(u^ε)‖_{Lᵖ} ≤ ‖D^h u‖_{Lᵖ}；
  - dqw_jensen_slice_mollify：磨光函数的逐线 Jensen 界。
* DqwSliceFatou.lean：
  - measurable_bndPoint_pair' / measurable_lintegral_slice_bndPoint：切片积分的可测性；
  - dqw_lintegral_liminf_slice_le：**路线图第 4 步**
    ∫⁻ y, liminf_j ∫⁻ t, ‖∂ᵢu^{ε_j}(bndPoint i t y)‖^r ≤ B（Fatou + nd_lintegral_split'）；
  - dqw_ae_liminf_slice_ne_top：逐线常数 Ψ y 对几乎每个 y 有限。

**上述缺口已在 dq-71 / dq-72 补齐**（`DqwWeakDeriv`、`DqwLineBound`、`DqwGlobal2`、
`DqwLimit`、`DqwPairing`、`DqwFinal`）。当时的待证事项是：取截断 χ ∈ C_c^∞(U)、w = χ·ũ，
h_k = 1/(k+2)、ε_j → 0，需证

∀ᵐ y, ∀ k, ∫⁻ t, ‖D^{h_k} w (bndPoint i t y)‖ₑ ^ r ≤ liminf_j ∫⁻ t, ‖∂ᵢ w^{ε_j}(bndPoint i t y)‖ₑ ^ r

（右端的 liminf 由 Fatou 满足 ∫⁻ y ≤ liminf_j ‖∂ᵢ w^{ε_j}‖^r ≤ B^r，见
BoundaryTools.bnd_lintegral_split'；逐 k 的 a.e. (y,t) 收敛需对 ε_j 作
Borel–Cantelli 对角线选取）。有了它，逐条直线用一维定理
dqw_exists_ac_of_diffQuot_bounded + dqw_diffQuot_tendsto_deriv_ae 即得
D^{h_k} w → g a.e.（g 取 limsup_k，故可测），再用 dqw_local_diffQuot_bound
与 dqw_eLpNorm_ae_limit_le 取到精确常数 C，最后「一致 Lᵖ 界 + a.e. 收敛 ⟹
与有界试验函数的配对收敛」（截断 + Markov + Hölder）给出弱导数恒等式。

### 4.7 定理已在 dq-72 完整证出（`1 < p ≤ ∞`，零 `sorry`）

上面的路线已全部落地，主定理现在只是一行转引：

```lean
theorem memW1p_of_diffQuot_bounded ... := by
  exact dqw_memW1p_of_diffQuot_bounded hUo hp1 hu i hC
```

证明在 `DqwFinal.lean` 的 `dqw_memW1p_of_diffQuot_bounded`（及其 `0 ≤ C` 形式
`dqw_memW1p_aux_succ`）。它把主定理的陈述**原样**证出（`1 < p ≤ ∞`，常数精确为 `C`，
不弱化任何假设），关键步骤如下：

1. **可测化**：取 `ũ := (U.indicator u)` 的可测代表元，使 `ũ =ᵐ U.indicator u`
   于整个 `volume`；差商界从 `u` 搬到 `ũ` 只在 `U ∩ (U - h)` 上逐点进行；
2. **截断穷竭**：用 Meyers–Serrin 的 `ms_exists_cutoff'` 得开集 `V m ⊇ msExh U m`、
   `ζ m`（`= 1` 于 `V m`、`tsupport ⊆ U`、`0 ≤ ζ m ≤ 1`），以及 `ρ m > 0` 使
   `thickening (ρ m) (msExh U m) ⊆ V m`；
3. **全局 `Lᵖ` 界**：`DqwGlobal.dqw_exists_global_diffQuot_bound`；
   `p = ⊤` 时改用第 8 步的 `dqw_exists_global_diffQuot_bound_two`（取 `q = 2`），
   其核心是「紧支撑 + 全局 `L^∞` 界 ⟹ 全局 `L²` 界」
   （`dqw_eLpNorm_two_le_of_tsupport_subset`）；
4. **a.e. 极限**：把移位序列 `h (· + N m)` 喂给 `dqw_global_ae_limit` 得 `G m`，
   在 `msExh U m` 上 `ζ m = 1`，故 `D^{h k}ũ → G m` a.e.；再用
   `dqw_ae_of_ae_restrict_iUnion` + `measurableSet_cauchy_atTop` 粘合到 `U` 上，
   由 `exists_stronglyMeasurable_limit_of_tendsto_ae` 取到可测的 `g`；
5. **常数精确的 `Lᵖ` 界**：逐 `m` 用 `dqw_eLpNorm_ae_limit_le`（Fatou）得
   `‖g‖_{Lᵖ(msExh U m)} ≤ ofReal C`，再用 `dqw_eLpNorm_le_of_iUnion_restrict`
   （或 `p = ⊤` 版）沿单调穷竭拼出 `‖g‖_{Lᵖ(U)} ≤ ofReal C`；
6. **配对（第 7 步）**：`DqwPairing.dqw_tendsto_integral_mul_of_ae`
   （「一致 `Lᵖ` 界 + a.e. 收敛 ⟹ 与有界函数配对收敛」，用高度截断 + 控制收敛
   手证，Mathlib 无 Vitali）。对 `φ ∈ C_c^∞(U)` 取 `m` 使 `tsupport φ ⊆ msExh U m`，
   则 `∫ ũ D^{-H_k}φ = -∫ D^{H_k}ũ · φ → -∫ g φ`，而左边 `→ ∫ ũ ∂ᵢφ`；
7. `C < 0` 时 `ofReal C = 0`，归约到 `C = 0`（`hC` 自动以 `C = 0` 成立）。

**本次改动的结构副作用**：为打破导入环（`DqwW1pRiesz` 原先 import
`DifferenceQuotientW1p`），把 `tendsto_integral_mul_diffQuot` 原样搬到新文件
`DqwTendsto.lean`，`DqwW1pRiesz` 改 import 它；于是本文件得以 import
`DqwFinal.lean`。


-/

open MeasureTheory
open Filter
open scoped Topology ENNReal

namespace LeanProject.PDE

variable {n : ℕ}

/-- **差商有界 ⟹ `u` 在 `U` 上属于 `W^{1,p}`**（`theorem:ch05-差商弱导数` (ii) 的修正陈述）。

`TODO(statement fixed)`：上一轮的陈述要求全局的 `HasWeakDeriv u g i`，那是**假**的
（反例见模块 docstring 第一节）；此处把检验函数限制为 `TestFunction U`
（光滑、紧支撑、`tsupport ⊆ U`），即 Evans 5.8.2 定理 (ii) 的
`u ∈ W^{1,p}(V)`（`V ⊂⊂ U`）形式。

## 剩余缺口（第四轮修正：不是极大函数）

**注意（本轮重要更正）**：模块 docstring 第 4.4–4.5 节说明了为何「逐线上确界
需要极大函数」这一判断是**错的**：用磨光 + liminf （`L(y) = liminf_ε ∫_t |∂ᵢ u^ε|^p`，
`∫ L ≤ C^p`）可以得到对 a.e. 直线、对**一切** `k` 同时成立的界
`‖D^{h_k}ũ_y‖_{Lᵖ(dt)} ≤ L(y)^{1/p}`，且常数是精确的 `C`。剩余缺口只在于：
把逐线 AC 代表元 `F_y` 拼成一个**联合可测**的 `g`（可测选取），或等价地证
`(L^{p'}(U))^* ≃ L^p(U)` 在本情形下的特例；三条可行路线见 4.5 节。

具体地：定理的**定量部分**已无障碍，即
「`‖∂ᵢ u^ε‖_{Lᵖ(K)} ≤ C`（与 `ε` 无关）」（Evans 证明的定量核心）与
「对 a.e. 直线 `y`，`sup_k ‖D^{h_k}ũ_y‖_{Lᵖ(dt)} ≤ L(y)^{1/p}`」。
真正缺的只是**可测选取 / 对偶表示**一步；它与极大函数无关。 -/
theorem memW1p_of_diffQuot_bounded {U : Set (EuclideanSpace ℝ (Fin n))} (hUo : IsOpen U)
    {p : ℝ≥0∞} (hp1 : 1 < p) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemLp u p (volume.restrict U)) (i : Fin n) {C : ℝ}
    (hC : ∀ h : ℝ, h ≠ 0 → |h| < 1 →
      eLpNorm (diffQuot i h u) p (volume.restrict (U ∩ {x | translate i h x ∈ U})) ≤
        ENNReal.ofReal C) :
    ∃ g, MemLp g p (volume.restrict U) ∧
      eLpNorm g p (volume.restrict U) ≤ ENNReal.ofReal C ∧
        ∀ φ, TestFunction U φ →
          ∫ x, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1) = -∫ x, g x * φ x := by
  exact dqw_memW1p_of_diffQuot_bounded hUo hp1 hu i hC


end LeanProject.PDE
