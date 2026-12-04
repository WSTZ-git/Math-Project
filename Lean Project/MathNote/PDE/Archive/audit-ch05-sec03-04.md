# 审计报告：Evans 第 5 章 §3–§4（`section-03.tex` / `section-04.tex`）

范围：`theorem` / `lemma` / `proposition` / `corollary`（外加 `definition:ch05-差商`），共 23 个环境。
判定口径：

* **A**：LaTeX 陈述已有真实对应的 Lean 定理（含等价改写；允许「假设的编码方式不同但互相可推」）。
* **B**：按字面直译的 Lean 陈述为**假**，Lean 已给最小修正并留有反例（`TODO(statement fixed)`）。
* **C**：陈述被**弱化**（去掉结论的一部分、或加额外假设回避困难），且原陈述本身不为假。
* **D**：缺失（无对应定理，或对应物只是另一个命题）。

审计日期：2026-12-02。基线：`sorry = 0`，`lake build MathNote.PDE.Chapter5` 通过（18609 jobs）。

---

## 1. 审计表

| # | label（LaTeX 行） | 判定 | Lean 声明 | 处理 |
|---|---|---|---|---|
| 1 | `theorem:ch05-光滑函数的局部逼近定理`（§3 L10） | A | `approxLocal`（`Approximation/Approximation.lean:483`） | 已完整；第 (1) 条的 `C^∞` 性与 `D^αu^ε = η_ε*D^αu` 分居 `mollify_contDiff`、`approx_iterDeriv_mollify`，未合并 |
| 2 | `lemma:ch05-光滑单位分解-p7R3`（§3 L345） | A | `exists_smoothPartitionOfUnity`（`Approximation/Approximation.lean:586`） | 已完整；LaTeX 的 `V_i ⋐ U`/局部有限蕴含 Lean 的 `closure U ⊆ ⋃`/`closure` 紧 |
| 3 | `corollary:紧集上的光滑单位分解定理`（§3 L564） | **D** | 无（`exists_smoothPartitionOfUnity_compact:630` 是**单截断函数**，不是从属分解） | 未补；缺失件见 §4.3 |
| 4 | `theorem:ch05-光滑函数的整体逼近定理`（§3 L639） | **B** | `exists_contDiffOn_approx_memWkp`（`Approximation/Approximation.lean:2843`）、`approxGlobal`（`:2864`） | 保留；`MemWkpOn` 结论为假的形式化，反例/论证见 §3.4 |
| 5 | `proposition:一阶弱导数链式法则`（§3 L919） | **C→A** | 原 `hasWeakDeriv_comp_one`（`Approximation/Approximation.lean:1330`，仅整体光滑）；**新补** `memWkpOn_comp_scalar`（`Tools/ScalarChainWkp.lean:92`） | **已补齐**（`u ∈ W^{1,p}(U)`、`1 ≤ p ≤ ∞`、`F ∈ C¹`、`|F'| ≤ C`、显式 `(F∘u)_{x_i} = F'(u)u_{x_i}`） |
| 6 | `lemma:正交平移变换为等距双射`（§3 L1055） | **C→A** | 原 `orthogonalAffine_isometry`（`Approximation/Approximation.lean:1357`）；**新补** `orthogonalAffine_isometry_full`（`Approximation/OrthogonalAffine.lean:31`） | **已补齐**（逆公式、双侧 Lipschitz 常数 1、`C^∞`） |
| 7 | `theorem:ch05-直到边界光滑的函数整体逼近定理`（§3 L1105） | **C（部分）** | `approxBoundary`（`Approximation/Approximation.lean:2908`，仅 `C^∞(U)`）；`cbApprox_of_isC1Boundary_one`（`Approximation/CbarDensity.lean:583`，`k=1` 无条件）；`cbApprox_of_isC1Boundary`（`:501`，一般 `k` 以扩张定理为假设） | 部分补齐；缺一般 `k` 的无条件形式与「`u ∈ C(U̅)` ⟹ 一致收敛」条，见 §4.7 |
| 8 | `proposition:ch05-复合Wkp`（§3 L1791） | **D** | 仅 `fderiv_comp_of_differentiableAt`/`fderiv_comp_apply`/`contDiff_comp_of_contDiff`（`Approximation/CompositionSobolev.lean:53/62/69`）、`iterDeriv_one_comp`（`FaDiBruno.lean:46`，光滑 `|α|=1`） | 未补；缺 `W^{k,p}` 复合、`C^k` 范数估计、Faà di Bruno 显式公式，见 §4.8 |
| 9 | `definition:ch05-差商`（§4 L10） | A | `diffQuot`/`shiftVec`/`translate`（`DifferenceQuotient/DifferenceQuotient.lean:117/124/129`） | 已完整（全函数化，定义域条件由后续定理的假设承担） |
| 10 | `proposition:紧集平移与紧参数平移集`（§4 L176） | **D→A** | 原无对应（`precompact_translate:169` 是另一命题）；**新补** `isCompact_minkowskiSum`（`DifferenceQuotient/TranslateCompact.lean:43`）、`isCompact_translate_of_isCompact`（`:51`）、`isCompact_iUnion_segments`（`:58`） | **已补齐** |
| 11 | `proposition:开集内部小幅平移后仍在原本开集中`（§4 L244） | **C→A** | 原 `translate_mem_of_mem_of_small`（`:181`，单点）、`precompact_translate`（`:169`，坐标方向、无 `⋐`）；**新补** `exists_segments_subset_of_isCompact_subset_open`（`TranslateCompact.lean:83`）、`exists_translate_subset_of_isCompact_subset_open`（`:110`） | **已补齐**（含「并集仍紧且含于 `U`」的 `⋐` 结论） |
| 12 | `theorem:ch05-差商的分部积分公式`（§4 L366） | A | `integral_diffQuot_mul`（`DifferenceQuotient/DifferenceQuotient.lean:200`） | 已完整（全空间 `L¹_loc` 形式比 LaTeX 的 `L¹_loc(U)`+`spt v ⋐ U` 更强，无需 `h` 的支撑条件） |
| 13 | `theorem:ch05-差商弱导数`（§4 L399） | **B** | `memW1p_of_diffQuot_bounded`（`DifferenceQuotient/DifferenceQuotientW1p.lean:322`） | 保留修正；原全局 `HasWeakDeriv` 结论为假（反例见 §3.13）；仍缺 (i) 的定量估计 |
| 14 | `proposition:ch05-平直边界附近的切向差商估计`（§4 L749） | **C** | `tangential_diffQuot_estimate`（`DifferenceQuotient/DifferenceQuotient.lean:1287`） | 未补；Lean 版把要证的 `L^p` 估计换成了假设，见 §4.14 |
| 15 | `theorem:ch05-W1infty局部刻画`（§4 L918） | **C（部分）** | `W1infty_iff_lipschitzOn`（`DifferenceQuotient/DifferenceQuotient.lean:1840`，只有 (1)） | 部分；(2) 的局部层版本 `extMemWkpOnLoc_exists_lipschitzOn_rep`（`WeakDeriv/LipschitzOnRep.lean:203`）已有 |
| 16 | `corollary:ch05-Lipschitz-W1infty`（§4 L1010） | **C** | `hasWeakDeriv_of_lipschitzOn`（`:1821`）、`W1infty_iff_lipschitz_norm`（`Extension/Extension.lean:1604`） | 未补；缺精确范数界 `‖Df‖_{L∞(U)} ≤ L` 与「`U` 上 Lipschitz」的表述 |
| 17 | `corollary:ch05-Wkinfty代表元`（§4 L1107） | **C（部分）** | `Wkinfty_iff_ck_lipschitz`（`Extension/Extension.lean:1708`，只有 `⟸`） | 部分；`⟹` 的局部层版本 `extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn`（`WeakDeriv/CkLipschitzRep.lean:167`）已有；范数等价未组装 |
| 18 | `lemma:ch05-片状Wkp`（§4 L1406） | **C（严重）** | `memWkpOn_patch`（`Extension/Extension.lean:135`） | 未补；现陈述只是把全局 `W^{k,p}(ℝⁿ)` 限制到 `U`/`Uᶜ`，见 §4.18 |
| 19 | `lemma:ch05-高阶反射`（§4 L1941） | **C（部分）** | `exists_reflectHalfSpace_memWkp`（`Extension/Extension.lean:3072`）、`exists_reflectCoeff`（`:183`） | 部分；`W^{k,p}` 部分已证，缺 `C^{k-1}` 正则性、范数估计、系数唯一性 |
| 20 | `lemma:ch05-边界拉直覆盖`（§4 L2144） | **C（部分）** | `exists_boundaryFlatteningCover`（`Extension/Extension.lean:974`）、`ext_exists_boundaryFlatteningCover_data`（`:4192`） | 部分；缺内部片 `W_0`、目标球、`|det DΦ_i| = 1`、`Φ_i(W_i∩∂U)=B^0` |
| 21 | `theorem:ch05-扩张定理`（§4 L2508） | **D（部分）** | `extension_exists`（`Extension/ExtensionExists.lean:414`，`k=1`、存在性、无范数估计、无支撑控制） | 未补齐；详见 §4.21 |
| 22 | `theorem:ch05-W1infty刻画`（§4 L2918） | **C** | `W1infty_iff_lipschitz_norm`（`Extension/Extension.lean:1604`，只有 `⟸`） | 未补；`⟹`（代表元 + 范数等价）可用局部层代表元定理组装，见 §4.22 |
| 23 | `corollary:ch05-Wkinfty刻画`（§4 L3078） | **C** | `Wkinfty_iff_ck_lipschitz`（`Extension/Extension.lean:1708`，只有 `⟸`） | 同上（§4.23） |

统计（补齐前）：A 4 条（1、2、9、12），B 2 条（4、13），C 14 条（5、6、7、10、11、14–20、22、23），D 3 条（3、8、21）。
补齐后：A 8 条（1、2、5、6、9、10、11、12），B 2 条，C 10 条，D 3 条。

---

## 2. 补齐清单（本轮新增，均 0 sorry，`#print axioms` 只含三条标准公理）

### 2.1 `DifferenceQuotient/TranslateCompact.lean`（新文件）

* `minkowskiSum`（:26）：`K + A = {y | ∃ x ∈ K, ∃ a ∈ A, x + a = y}`（避免 `Set` 点式加法实例的合一问题）。
* `isCompact_minkowskiSum`（:43）：`K`、`A` 紧 ⟹ `K + A` 紧。对应 `proposition:紧集平移与紧参数平移集` 第一句。
* `isCompact_translate_of_isCompact`（:51）：`K + {a}` 紧。对应同命题 (1)。
* `isCompact_iUnion_segments`（:58）：`⋃_{j<m} {x + t a_j | x ∈ K, t ∈ [0,1]}` 紧。对应同命题 (2)。
* `exists_segments_subset_of_isCompact_subset_open`（:83）：`U` 开、`closure V` 紧且 `⊆ U` ⟹ `∃ δ>0`，`|a_j|<δ` 时各线段并集紧且 `⊆ U`。
* `exists_translate_subset_of_isCompact_subset_open`（:110）：特例 `closure V + {a} ⊆ U`。

对应 `proposition:开集内部小幅平移后仍在原本开集中`（把 `δ = dist(V,∂U)` 用 `cthickening δ (closure V) ⊆ U` 刻画）。

### 2.2 `Tools/ScalarChainWkp.lean`（新文件）

* `HasWeakDeriv.add_const`（:37）：`HasWeakDeriv u g i ⟹ HasWeakDeriv (u + c) g i`。
* `hasWeakDeriv_comp_scalar'`（:58）：`F ∈ C¹`、`|F'| ≤ C`（**无** `F 0 = 0`）⟹ `HasWeakDeriv (F∘u) (F'(u)·g) i`。
* `memWkpOn_comp_scalar`（:92）：**`proposition:一阶弱导数链式法则` 的完整形式**：
  `volume U < ∞`、`u ∈ W^{1,p}(U)`、`1 ≤ p ≤ ∞`、`F ∈ C¹`、`|F'| ≤ C`
  ⟹ `F∘u ∈ W^{1,p}(U)`，且 `∀ i, ∃ g, HasWeakDeriv u g i ∧ MemLp g p (U) ∧ HasWeakDeriv (F∘u) (F'(u)·g) i`。

  `U` 有界只用于「常数 `F 0 ∈ L^p(U)`」，故陈述取 `volume U < ∞`。

### 2.3 `Approximation/OrthogonalAffine.lean`（新文件）

* `orthogonalAffine_isometry_full`（:31）：`T y = Q y + x₀` 等距、双射、`T⁻¹ x = Q.symm (x-x₀)`（左右逆两条恒等式）、`T` 与 `T⁻¹` 均 `LipschitzWith 1`、均 `C^∞`。

三个新文件已加入 `Chapter5.lean` 的 import（:174–176），`lake build` 确认被编译（job 数 18613）。

---

## 3. B 类清单（每条带反例/论证）

### 3.4 `theorem:ch05-光滑函数的整体逼近定理`
按字面把 Evans 的 `u_m ∈ C^∞(U) ∩ W^{k,p}(U)` 译为 `MemWkpOn p k U (uₘ m)` 是**假的形式化**：
本库 `MemWkpOn` 用**全空间**弱导数（试验函数可取支撑在 `U` 之外），而 Meyers–Serrin 级数
`Σ_j φ_j` 满足 `Σ_j η_j = 1` 于 `U`、在 `Uᶜ` 上恒为 `0`，于 `∂U` 处必然不连续，故**不可能**
有全空间弱导数。Lean 修正为 `ContDiffOn ⊤ U (uₘ m)` + `iterDeriv (uₘ m) α ∈ L^p(U)`，
这正是 Evans 局部语义下的 `C^∞(U) ∩ W^{k,p}(U)`（`C^∞` 函数的 `W^{k,p}(U)` 即各阶经典导数属于 `L^p(U)`）。

### 3.13 `theorem:ch05-差商弱导数`
原陈述要求**全局** `HasWeakDeriv u g i`（对一切 `φ ∈ C_c^∞(ℝⁿ)` 分部积分）。
反例（`DifferenceQuotientW1p.lean` 模块 docstring；`Status.lean` 亦记）：`n = 1`、`U = (0,1)`、
`u = 1_U`、`C = 0`。则 `u ∈ L^p(U)`、`D^h u ≡ 0` 于 `U` 内部（`h` 充分小），差商界成立；
但 `∫ u ∂φ = φ(1) − φ(0)`，只能由测度 `δ_1 − δ_0` 表示，任何 `g =ᵐ 0` 于 `U` 的 `L^p`
函数都不满足恒等式。加上 `hout : ∀ x ∉ U, u x = 0` 仍不够（`δ` 项来自界面，而非 `U` 外的值）。
修正：检验函数限制为 `TestFunction U`（Evans 的 `u ∈ W^{1,p}(V)`、`V ⋐ U` 形式），`1 < p`（`p = 1` 时 Evans 亦注明断言 (ii) 不成立）。

（另两条"原 Lean 陈述为假"的记录已并入 C 类说明：`W1infty_iff_lipschitz_norm` 与
`Wkinfty_iff_ck_lipschitz` 的 `↔`。它们的反例是：单点指示函数 `1_{x₀} =ᵐ 0` 使 `MemWkpOn ⊤ 1 U u`
成立但不局部 Lipschitz；以及 `k = 0`、`u x = 1/x`、`u = 1_{[2,3]}`、`v ≡ 0`、`U = ball 0 1`
（右端 `a.e.` 太弱）。但 Evans 的 `(2)` 本是**代表元**陈述、为真，故相对 LaTeX 判 C 而非 B。）

---

## 4. 未能补齐：逐条缺失件与最小替代

### 4.3 `corollary:紧集上的光滑单位分解定理`（D）
缺失件：`K` 紧、`K ⊆ ⋃_{i≤N} V_i`（`V_i` 开，**不要求**相对紧）⟹ `∃ ζ_i ∈ C_c^∞(V_i)`，
`0 ≤ ζ_i ≤ 1`、`Σ_{i≤N} ζ_i = 1` 于 `K`。
最小替代：`exists_smoothPartitionOfUnity_compact`（单截断函数，足以支撑 `extension_exists`
的组装；后者实际用的是更强的 `ext_exists_partitionOfUnity_compact`）。
补齐路线：`K` 的每点取球 `B_x ⋐ V_i(x)` ⟹ 有限子覆盖 `{B_j}` ⟹ 放大球 `B'_j`（`closure B'_j ⊆ V_i(j)`）
⟹ 对覆盖 `{B'_j}` 用 `exists_smoothPartitionOfUnity` ⟹ 按 `i(j)` 把 `ζ_j` 分组求和。
技术障碍：分组后的 `ζ_i = Σ_{i(j)=i} ζ_j` 需 `tsupport` 的有限并估计与 `0 ≤ ζ_i ≤ 1`
（后者需总和无条件 `=1` 或再归一化），约 150–250 行。

### 4.7 `theorem:ch05-直到边界光滑的函数整体逼近定理`（C，部分）
已给：`k = 0`（`cbApprox_of_isC1Boundary_zero`）、`k = 1`、`1 ≤ p < ∞`（`cbApprox_of_isC1Boundary_one`，
无条件，`uₘ` 全空间 `C^∞`、`MemWkpOn p 1 U (uₘ m)`、逐 `α` 收敛）；一般 `k` 以扩张定理为假设（`cbApprox_of_isC1Boundary`）。
缺失件：一般 `k ≥ 2` 的无条件形式（唯一输入 = 扩张定理 `extension_exists` 的 `k ≥ 2` 情形）；
以及 LaTeX 的第二段「若 `u ∈ C(U̅)`，则同一列可取得在 `U̅` 上一致收敛」。
最小替代：`approxBoundary`（只给 `C^∞(U)`）+ `cbApprox_of_isC1Boundary`（以 `hext` 为假设）。

### 4.8 `proposition:ch05-复合Wkp`（D）
缺失件（三块）：
1. `u ∈ W^{k,p}(B) ⟹ u∘Φ ∈ W^{k,p}(W)`（`Φ` 为 `C^k` 微分同胚，`W,B` 有界开）；
2. 范数估计 `‖u∘Φ‖_{W^{k,p}(W)} ≤ C(n,k,p,M)‖u‖_{W^{k,p}(B)}`；
3. Faà di Bruno 显式公式 `D^α(u∘Φ)(x) = Σ c_{α,β,γ} (D^βu)(Φx) ∏ D^{γ^r}Φ(x)` 及 `u ∈ W^{k,p}` 时的 a.e. 形式。
已有：仅光滑 `|α| = 1` 的链式法则（`fderiv_comp_of_differentiableAt`、`iterDeriv_one_comp`）。
最小替代：`k = 1`、`p ≠ ⊤` 的版本在 `Extension.ext_memWkpOn_comp_of_memWkp`（`Extension.lean:4525`）
中已证（带 `L^p` 换元估计，但无 `M` 的显式常数）；范数估计需要对每个 `α` 的 Leibniz/Faà di Bruno 展开
逐项估界，再对 `C^k` 微分同胚的换元 Jacobi 行列式估界。

### 4.14 `proposition:ch05-平直边界附近的切向差商估计`（C）
LaTeX：`U = B(0,R) ∩ {x_n>0}`、`V = B(0,r) ∩ {x_n>0}`，`i < n`、`0<|h|<R−r` ⟹
`∫_V |D_i^h u|^p ≤ ∫_U |u_{x_i}|^p`；特例 `R=1, r=1/2` 时对 `0<|h|<1/2` 成立（尽管 `V ⋐ U` 不成立）。
Lean `tangential_diffQuot_estimate` 的实际陈述：**假设**差商在 `U` 上一致 `L^p` 界 `C`，结论
`iterDeriv u [i] ∈ L^p(U)`——把要证的估计换成了假设。
最小替代：`hasWeakDeriv_fderiv_of_lipschitzOn` + 差商的分部积分（对 `p=2` 可用 `diffQuot_tendsto_weakDeriv`）。
补齐路线：沿 `i` 方向用 `diffQuot_eq_intervalIntegral_of_contDiff`（磨光近似）或
`LineIntegral` 的 ACL 定理（`lineIntegral_sub_eq_integral_of_hasWeakDeriv`）做切片 FTC，
再对 `V` 积分并用 Tonelli；关键是 `V` 的切片区间长度 ≤ `U` 的对应长度（这正是 `V ⊆ U` 与 `i < n` 的作用）。

### 4.15 `theorem:ch05-W1infty局部刻画`（C，部分）
缺失件：(2) `f ∈ W^{1,∞}_loc(U) ⟹ ∃` 代表元 `f̃` 局部 Lipschitz，且 `Lip(f̃|_B) ≤ ‖Df‖_{L∞(W)}`
（`B ⋐ W ⋐ U`）。
已有：局部层 `extMemWkpOnLoc_exists_lipschitzOn_rep`（`WeakDeriv/LipschitzOnRep.lean:203`）给出
`LocallyLipschitzOn U vtilde`、`vtilde =ᵐ u`、且 `Lip(vtilde|_W) ≤ Σ_i ‖g_i‖_{L∞(W)}`。
组装缺口：(a) `MemWkpOn ⊤ 1 U ⟹ extMemWkpOnLoc ⊤ 1 U`（全局弱导数 ⟹ 局部弱导数，应可
由 `HasWeakDeriv.integral_eq_neg` 直接给）；(b) `Σ_i ‖g_i‖` 与 `‖Df‖`（梯度的算子范数上界）之间的常数换算。

### 4.16 `corollary:ch05-Lipschitz-W1infty`（C）
缺失件：`f : U → ℝ` 在 `U` 上 Lipschitz（常数 `L`）⟹ `f ∈ W^{1,∞}(U)`、`‖Df‖_{L∞(U)} ≤ L`。
已有：`hasWeakDeriv_of_lipschitzOn`（全局局部 Lipschitz ⟹ 各方向弱导数存在）、
`W1infty_iff_lipschitz_norm`（全局局部 Lipschitz ⟹ `MemWkpOn ⊤ 1 U`，但 `L^∞` 界来自局部 Lipschitz 常数，不是 `L`）。
缺口：(a) 把 `U` 上的 Lipschitz 函数延拓为全空间局部 Lipschitz（McShane/Kirszbraun；
Mathlib 有 `LipschitzOnWith.extend` 之类，需核名），或用 `U` 上的差商直接证弱导数；
(b) 精确常数 `‖Df‖_{L∞(U)} ≤ L`（由差商逐点界 + a.e. 唯一性）。

### 4.17 / 4.23 `corollary:ch05-Wkinfty代表元` / `corollary:ch05-Wkinfty刻画`（C）
缺失件：`u ∈ W^{k,∞}(U) ⟺ u` 有代表元 `ũ ∈ C^{k-1,1}(U̅)`，且
`C^{-1}‖ũ‖_{C^{k-1,1}} ≤ ‖u‖_{W^{k,∞}} ≤ C‖ũ‖_{C^{k-1,1}}`（`U` 凸开，或 `U` 有界开、`∂U ∈ C¹`）。
已有：`Wkinfty_iff_ck_lipschitz`（`⟸`，全空间 a.e. 版）；`⟹` 的局部层版本
`extMemWkpOnLoc_exists_iterDeriv_locallyLipschitzOn`（`WeakDeriv/CkLipschitzRep.lean:167`）。
缺口：层桥（`MemWkpOn → extMemWkpOnLoc`）、代表元在 `U̅` 上的连续性（需凸性或 `C¹` 边界的延拓）、
以及 `WkinftyNorm.lean` 中已定义的 `cLipNorm` 的双侧不等式组装（该文件只定义了范数与常数，未证等价）。

### 4.18 `lemma:ch05-片状Wkp`（C，严重）
LaTeX：`f ∈ C^{k-1}(B)`、`f|_{B^±} ∈ W^{k,p}(B^±)` ⟹ `f ∈ W^{k,p}(B)`，且 `D^α f` 等于分片弱导数 a.e.
Lean `memWkpOn_patch`：`w ∈ W^{k,p}(ℝⁿ) ⟹ w|_U ∈ W^{k,p}(U) ∧ w|_{Uᶜ} ∈ W^{k,p}(Uᶜ)`（`mono_set` 的平凡推论），
既无 `C^{k-1}` 假设、也无拼接结论。**这是本组最严重的弱化之一**。
已有：`hasWeakDeriv_piecewise`（`Extension.lean:315`）覆盖 `k = 1` 的「分片 `C¹` + 界面连续 ⟹ 弱导数」；
`memWkpOn_of_hasWeakDeriv` 可把逐方向弱导数组装成多重指标。
补齐路线：对 `k = 1`，把两侧函数分别沿法向偶/奇延拓（或先用 `C¹` 逼近 + `HasWeakDeriv.of_tendsto_l1`）
把「`W^{1,p}` 的两侧 + 界面连续」化归到 `hasWeakDeriv_piecewise`；`k ≥ 2` 需先证界面直到 `k-1` 阶的
单侧导数匹配（由 `f ∈ C^{k-1}` 自动成立），再对 `k` 归纳。

### 4.19 `lemma:ch05-高阶反射`（C，部分）
LaTeX 情形 1：`u ∈ C^k(B^+)` ⟹ `ū ∈ C^{k-1}(B)`、`ū|_{B^±} ∈ C^k`、`ū ∈ W^{k,p}(B)`、
`‖ū‖_{W^{k,p}(B)} ≤ C‖u‖_{W^{k,p}(B^+)}`；情形 2：`p = ∞` 用 `C^{k-1}` 代表元，结论带 `C^{k-1,1}` 与范数估计。
已有：`exists_reflectHalfSpace_memWkp`（`W^{k,p}` 归属 + `EqOn`，对任意 `p` 含 `⊤` 统一处理）、
`exists_reflectCoeff`（Vandermonde 系数存在）。
缺口：(a) `ū ∈ C^{k-1}(B)` 与单侧 `C^k` 正则性（需对反射公式做逐阶求导与匹配条件的代数验证）；
(b) 范数估计（需 `ext_memLp_reflFamily` 的定量版：每条剪切的 `L^p` 范数放大 `(j+1)^{1/p}`，
再对 `Fin (m+1)` 求和）；(c) 系数唯一性（Vandermonde 矩阵非奇异，约 20 行，可低成本补）。

### 4.20 `lemma:ch05-边界拉直覆盖`（C，部分）
LaTeX 结论：(1) `W_0 ⋐ U`、`W_1,…,W_N ⋐ V`、`U̅ ⊆ ⋃ W_i`；
(2) `Φ_i : W_i → B(0,r_i)` 为 `C^k` 微分同胚、`|det DΦ_i| = |det DΦ_i^{-1}| = 1`、
`Φ_i(W_i∩U) = B^+(0,r_i)`、`Φ_i(W_i∩∂U) = B^0(0,r_i)`。
已有：`exists_boundaryFlatteningCover`（有限开覆盖、`V_i ⊆ Ψ_i.source`）；
`ext_exists_boundaryFlatteningCover_data`（加 `C¹` 双向、`Ψ''(U∩V_i) = target ∩ {0<y_t}`）。
缺口：内部片 `W_0`（可由 `U` 紧穷尽或 `exists_smoothPartitionOfUnity_compact` 取球得到）、
`|det DΦ_i| = 1`（可通过复合一个线性伸缩把 `det` 归一，但会改变 `B(0,r_i)` 的半径；
或改用「目标为有界开集」的等价陈述）、`Φ_i(W_i∩∂U) = B^0`（由 `hflat` 与 `∂U` 的像推）。

### 4.21 `theorem:ch05-扩张定理`（D，部分）——**本组最大缺口**
LaTeX：`k ≥ 1`、`1 ≤ p ≤ ∞`、`U` 有界开、`∂U ∈ C^k`、`U ⋐ V` ⟹ 存在**有界线性算子**
`E_k : W^{k,p}(U) → W^{k,p}(ℝⁿ)`，使 (i) `E_k u = u` a.e. 于 `U`；(ii) `spt E_k u ⋐ V`；
(iii) `‖E_k u‖_{W^{k,p}(ℝⁿ)} ≤ C‖u‖_{W^{k,p}(U)}`，`C = C(n,k,p,U,V)`。

现状（`ExtensionExists.lean:414`）：`k = 1`、`1 ≤ p < ∞`、**存在性**：`∃ ũ, MemWkpOn p 1 univ ũ ∧ EqOn ũ u U`。
无范数估计、无支撑控制、无线性性、无 `k ≥ 2`、`p = ∞` 未覆盖（虽然 `ext_extension_exists_halfSpace`
覆盖任意 `p`，但一般区域未组装）。

已证的三块（`Extension.lean` 模块头）：(i) 微分同胚不变性 `ext_memWkpOn_comp_of_memWkp:4525`；
(iii) 单位分解 `ext_exists_partitionOfUnity_compact:4781`；以及拉平覆盖、局部反射
`ext_exists_chart_piece`（`ExtensionExists.lean:231`）、目标侧截断乘积法则、半空间局部偶反射
`ext_exists_halfspaceOn_reflection_memWkp`（`WeakDeriv/WeakDerivOn.lean:1271`）。
注意：`Extension.lean:46` 的「(ii) 局部反射未完成」已**过时**——`ExtensionExists.lean` 用局部弱导数层
（`extHasWeakDerivOn`）绕过了形式问题并完成了 `k = 1` 组装。

最小替代（已可用的下游结论）：
* `cbApprox_of_isC1Boundary_one`（`CbarDensity.lean:583`）：`k = 1` 的「直到边界光滑逼近」无条件成立；
* `ext_extension_exists_halfSpace` / `_open`（`Extension.lean:3159/3174`）：半空间任意 `k`、任意 `p`（无范数估计）；
* `ext_extension_exists_zero`：`k = 0` 任意可测集。

补齐 `k = 1` 带范数估计还缺的具体件（按依赖顺序）：
1. **反射的定量 `L^p` 估计**：`‖extReflFamily m c g is‖_{L^p(ℝⁿ)} ≤ C_refl Σ_j ‖g is‖_{L^p(H)}`。
   现有 `ext_memLp_reflFamily` 只给归属；需把 `ext_lintegral_comp_mul_le`（换元 `∫⁻ |f∘A| ≤
   |det A|^{-1} ∫⁻|f|` 或反向）与有限和组装成显式常数。
2. **坐标卡拉回的定量估计**：`‖θ·(v∘Ψ)‖_{W^{1,p}(ℝⁿ)} ≤ C_Ψ,θ ‖v‖_{W^{1,p}(H)}`。
   现有 `ext_eLpNorm_comp_le` 给 `L^p` 部分；导数部分需 `ext_hasWeakDeriv_mul_comp_of_memWkp`
   的候选导数 `Σ_k g_k(Ψ·)∂_iΨ_k` 的 `L^p` 界（对 `k` 有限和用 `eLpNorm_sum_le` + `∂_iΨ_k` 的界）。
3. **单位分解的定量求和**：`wkpENorm p 1 univ (Σ_k P_k) ≤ Σ_k wkpENorm p 1 univ (P_k)`
   （`wkpENorm_add_le` 的有限和版）。
4. **常数与 `u` 无关**：所有常数只依赖 `θ_k, Ψ_i`（由 `U,V` 经选择得到），故可打包为
   `∃ C, ∀ u, ...`；若要真正的「有界线性算子」，需把构造显式化为一个函数 `E`，并证
   `E(u+v)=Eu+Ev`、`E(cu)=cEu`（逐片构造均为线性，但 `Classical.choose` 的选取需固定）。
5. **支撑控制** (ii)：把边界卡换成 `Ψ_i.restr B_i`（`B_i ⊆ V` 为小球），则
   `(Ψ_i.restr B_i).target = Ψ_i '' B_i`、`(Ψ_i.restr B_i) '' (U ∩ V_i ∩ B_i) = target ∩ {0<y_t}`，
   于是各片支撑含于 `U ∪ ⋃ B_i ⊆ V`。这一步需要重做 `ext_exists_chart_piece` 的 `hflat` 匹配。
`k ≥ 2` 还额外需要：`C^k` 微分同胚下的 `k` 阶链式法则与 `wkpENorm` 双侧控制
（本库 `CompositionSobolev` 只到 `k = 1`；见 §4.8）。

### 4.22 `theorem:ch05-W1infty刻画`（C）
LaTeX：`U` 有界开、`∂U ∈ C¹` ⟹ `W^{1,∞}(U) ∋ u ↦ ũ ∈ C^{0,1}(U̅)` 是线性双射，
且 `C^{-1}‖ũ‖_{C^{0,1}} ≤ ‖u‖_{W^{1,∞}} ≤ C‖ũ‖_{C^{0,1}}`。
已有：`⟸`（`W1infty_iff_lipschitz_norm`）；`⟹` 的局部层版本（`extMemWkpOnLoc_exists_lipschitzOn_rep`）。
缺口：(a) 层桥；(b) 代表元在 `U̅` 上的连续性（需 `∂U ∈ C¹` + 延拓；`U` 有界时由 `ext_extension_exists_*`
只能给 `k = 1`、`p < ∞`）；(c) 双侧范数不等式的组装（`‖u‖_{W^{1,∞}}` 是 `wkpENorm` 的 `⊤` 情形，
`‖ũ‖_{C^{0,1}}` 是 `cLipNorm 1 U`，见 `WeakDeriv/WkinftyNorm.lean:74/87`）。

---

## 5. 验证

* `bash MathNote/PDE/Archive/_tooling/scripts/sorrycount.sh` → **0**（整行 `sorry` 与剥离注释后的 `\bsorry\b` 均为空）。
* `lake build MathNote.PDE.Chapter5` → **Build completed successfully (18613 jobs)**，0 error（日志中 `error` 出现 0 次）。
* `#print axioms`（新定理）：
  * `memWkpOn_comp_scalar`、`hasWeakDeriv_comp_scalar'`、`HasWeakDeriv.add_const`
  * `isCompact_minkowskiSum`、`isCompact_translate_of_isCompact`、`isCompact_iUnion_segments`、
    `exists_segments_subset_of_isCompact_subset_open`、`exists_translate_subset_of_isCompact_subset_open`
  * `orthogonalAffine_isometry_full`
  均只依赖 `[propext, Classical.choice, Quot.sound]`。
* 声明无重复（新文件内 `grep` 检查）。
