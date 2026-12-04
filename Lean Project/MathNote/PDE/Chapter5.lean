import MathNote.PDE.WeakDeriv.WeakDeriv
import MathNote.PDE.WeakDeriv.Sobolev
import MathNote.PDE.WeakDeriv.Product
import MathNote.PDE.WeakDeriv.MultiIndex
import MathNote.PDE.Inequalities.Inequalities
import MathNote.PDE.Tools.ChangeOfVariables
import MathNote.PDE.WeakDeriv.Uniqueness
import MathNote.PDE.WeakDeriv.MultiUniqueness
import MathNote.PDE.WeakDeriv.WkpNorm
import MathNote.PDE.WeakDeriv.Completeness
import MathNote.PDE.Approximation.CompositionSobolev
import MathNote.PDE.Approximation.CompositionLp
import MathNote.PDE.Approximation.CompositionWkp
import MathNote.PDE.Approximation.SecondOrder
import MathNote.PDE.Approximation.FaDiBruno
import MathNote.PDE.Holder.Holder
import MathNote.PDE.Holder.HolderNorm
import MathNote.PDE.WeakDeriv.SobolevBasic
import MathNote.PDE.WeakDeriv.Ch05RadialGeneralP
import MathNote.PDE.WeakDeriv.WeakDerivPerm
import MathNote.PDE.Holder.Ch05HolderExamples
import MathNote.PDE.WeakDeriv.WkpNormCompare
import MathNote.PDE.WeakDeriv.SobolevInfty
import MathNote.PDE.WeakDeriv.LocalLp
import MathNote.PDE.WeakDeriv.SobolevInfty0
import MathNote.PDE.WeakDeriv.WkpComplete
import MathNote.PDE.WeakDeriv.WeakDerivProps
import MathNote.PDE.WeakDeriv.ContinuousWeakDeriv
import MathNote.PDE.Tools.Mollifier
import MathNote.PDE.Tools.LpTools
import MathNote.PDE.Tools.LineIntegral
import MathNote.PDE.Tools.RelativeCompact
import MathNote.PDE.Trace.BoundaryTools
import MathNote.PDE.Trace.AreaFormula
import MathNote.PDE.Trace.GraphGaussGreen
import MathNote.PDE.Trace.TraceBase
import MathNote.PDE.Approximation.Approximation
import MathNote.PDE.DifferenceQuotient.DifferenceQuotient
import MathNote.PDE.Extension.Extension
import MathNote.PDE.WeakDeriv.WeakDerivOn
import MathNote.PDE.WeakDeriv.LipschitzRep
import MathNote.PDE.WeakDeriv.LipschitzOnRep
import MathNote.PDE.WeakDeriv.WeakDerivOnCongr
import MathNote.PDE.WeakDeriv.LipschitzRepK
import MathNote.PDE.WeakDeriv.LocalDerivAppend
import MathNote.PDE.WeakDeriv.AclLineInvariant
import MathNote.PDE.WeakDeriv.SliceFormula
import MathNote.PDE.WeakDeriv.PartialDerivFromWeak
import MathNote.PDE.WeakDeriv.CkLipschitzRep
import MathNote.PDE.WeakDeriv.WkinftyNormCompare
import MathNote.PDE.WeakDeriv.Ch05DensePole
import MathNote.PDE.WeakDeriv.Ch05DensePoleSeries
import MathNote.PDE.WeakDeriv.LpInfLipschitz
import MathNote.PDE.Extension.ExtensionExists
import MathNote.PDE.Approximation.HEqualsW
import MathNote.PDE.Approximation.CbarDensity
import MathNote.PDE.Trace.Trace
import MathNote.PDE.Trace.SurfaceVectorMeasure
import MathNote.PDE.Trace.DomainDivergence
import MathNote.PDE.Trace.GraphAreaEquiv
import MathNote.PDE.Inequalities.SobolevInequality
import MathNote.PDE.Compactness.Compactness
import MathNote.PDE.DifferenceQuotient.DifferenceQuotientW1p
import MathNote.PDE.DifferenceQuotient.DqwAclCore
import MathNote.PDE.Inequalities.Hardy
import MathNote.PDE.Inequalities.HardyGeneralP
import MathNote.PDE.AdditionalTopics.AdditionalTopics
import MathNote.PDE.TimeCalculus.OtherSpaces
import MathNote.PDE.TimeCalculus.H1ZeroSpace
import MathNote.PDE.TimeCalculus.H1ZeroTriple
import MathNote.PDE.TimeCalculus.HmSpace
import MathNote.PDE.TimeCalculus.HmSpaceClosed
import MathNote.PDE.TimeCalculus.HmZeroVStar
import MathNote.PDE.TimeCalculus.BetterSpaceMapAux
import MathNote.PDE.TimeCalculus.BetterSpaceMapAssembly
import MathNote.PDE.TimeCalculus.BetterSpaceMapFinal
import MathNote.PDE.TimeCalculus.BetterSpaceMapVStar
import MathNote.PDE.TimeCalculus.BetterSpaceMapVStarCont
import MathNote.PDE.TimeCalculus.BetterSpaceMapVStarMeas
import MathNote.PDE.TimeCalculus.BetterSpaceMapLM
import MathNote.PDE.TimeCalculus.HmDerivLpTime
import MathNote.PDE.TimeCalculus.BetterSpaceMapPairing
import MathNote.PDE.TimeCalculus.BetterSpaceMapZeroTrace
import MathNote.PDE.TimeCalculus.BetterSpaceMapTestClass
import MathNote.PDE.TimeCalculus.BetterSpaceMapL2Data
import MathNote.PDE.TimeCalculus.BetterSpaceMapDerivIdentity
import MathNote.PDE.TimeCalculus.BetterSpaceMapTail
import MathNote.PDE.TimeCalculus.BetterSpaceMapFunctional
import MathNote.PDE.TimeCalculus.BetterSpaceMapMeasurable
import MathNote.PDE.TimeCalculus.BetterSpaceMapHneg1
import MathNote.PDE.TimeCalculus.BetterSpaceMapCommute
import MathNote.PDE.TimeCalculus.BetterSpaceMapHneg1Bound
import MathNote.PDE.TimeCalculus.BetterSpaceMapHneg1Meas
import MathNote.PDE.TimeCalculus.BetterSpaceMapCompat
import MathNote.PDE.TimeCalculus.BetterSpaceMapHmENormClass
import MathNote.PDE.TimeCalculus.BetterSpaceMapImgClass
import MathNote.PDE.TimeCalculus.BetterSpaceMapNeg
import MathNote.PDE.TimeCalculus.HkSpace
import MathNote.PDE.TimeCalculus.HkDensity
import MathNote.PDE.Tools.LpTimeComp
import MathNote.PDE.TimeCalculus.HkGelfand
import MathNote.PDE.TimeCalculus.HkGelfandLp
import MathNote.PDE.Tools.LpValuedMeasurable
import MathNote.PDE.TimeCalculus.GelfandDeriv
import MathNote.PDE.Tools.LpTimeDense
import MathNote.PDE.Tools.Minkowski
import MathNote.PDE.TimeCalculus.MollifyTime
import MathNote.PDE.TimeCalculus.MollifyL2
import MathNote.PDE.TimeCalculus.MollifyELp
import MathNote.PDE.TimeCalculus.MollifyDeriv
import MathNote.PDE.TimeCalculus.MollifyGelfand
import MathNote.PDE.TimeCalculus.MollifyVstar
import MathNote.PDE.TimeCalculus.GelfandTriple
import MathNote.PDE.TimeCalculus.VStarCalculus
import MathNote.PDE.TimeCalculus.VStarSetIntegral
import MathNote.PDE.Tools.ScalarChain
import MathNote.PDE.AdditionalTopics.Exercises
import MathNote.PDE.Fourier.Fourier
import MathNote.PDE.Fourier.FourierSobolev
import MathNote.PDE.Fourier.FourierAlgebra
import MathNote.PDE.Fourier.FourierHs
import MathNote.PDE.Fourier.PolyEquiv
import MathNote.PDE.Fourier.FourierHkQuant
import MathNote.PDE.Fourier.FourierHkNorm
import MathNote.PDE.Fourier.FourierHkReverse
import MathNote.PDE.Fourier.FourierHkReverseMain
import MathNote.PDE.Fourier.FourierHkBoxNorm
import MathNote.PDE.Fourier.FourierEvans
import MathNote.PDE.Fourier.FourierEvansHk
import MathNote.PDE.Fourier.FourierEvansHkL2
import MathNote.PDE.Fourier.HsHilbert
import MathNote.PDE.Approximation.CinftyDenseL2
import MathNote.PDE.Trace.TraceLayer
import MathNote.PDE.Tools.NormalACL
import MathNote.PDE.DifferenceQuotient.DqwAC
import MathNote.PDE.DifferenceQuotient.DqwAC2
import MathNote.PDE.DifferenceQuotient.DqwW1pRiesz
import MathNote.PDE.DifferenceQuotient.DqwW1pRiesz2
import MathNote.PDE.DifferenceQuotient.DqwW1pAe
import MathNote.PDE.DifferenceQuotient.DqwSliceW1p
import MathNote.PDE.DifferenceQuotient.DqwMollifySlice
import MathNote.PDE.DifferenceQuotient.DqwSliceFatou
import MathNote.PDE.DifferenceQuotient.DqwBorelCantelli
import MathNote.PDE.DifferenceQuotient.DqwMollifyLocal
import MathNote.PDE.DifferenceQuotient.DqwMain
import MathNote.PDE.Trace.TraceACL
import MathNote.PDE.Trace.TraceLayer2
import MathNote.PDE.Trace.TraceKernel
import MathNote.PDE.Trace.TraceLayer3
import MathNote.PDE.Trace.TraceLayer4
import MathNote.PDE.Trace.TraceLayer5
import MathNote.PDE.Trace.TraceLayer6
import MathNote.PDE.Trace.TraceLayer7
import MathNote.PDE.Trace.TraceLayer8
import MathNote.PDE.Trace.TraceLayer9
import MathNote.PDE.Trace.TraceLayer10
import MathNote.PDE.Trace.TraceLayer11
import MathNote.PDE.DifferenceQuotient.DqwGlobal
import MathNote.PDE.DifferenceQuotient.DqwDiag
import MathNote.PDE.DifferenceQuotient.DqwLineBound
import MathNote.PDE.DifferenceQuotient.DqwWeakDeriv
import MathNote.PDE.DifferenceQuotient.DqwGlobal2
import MathNote.PDE.DifferenceQuotient.DqwLimit
import MathNote.PDE.DifferenceQuotient.DqwTendsto
import MathNote.PDE.DifferenceQuotient.DqwPairing
import MathNote.PDE.DifferenceQuotient.DqwFinal
import MathNote.PDE.WeakDeriv.ZeroGradient
import MathNote.PDE.WeakDeriv.OneDimHolder
import MathNote.PDE.Extension.W1inftyNorm
import MathNote.PDE.WeakDeriv.LocalLpTop
import MathNote.PDE.WeakDeriv.LocalFundLemma
import MathNote.PDE.WeakDeriv.LocalUniqueness
import MathNote.PDE.WeakDeriv.WkpNormLoc
import MathNote.PDE.Tools.LpComplete
import MathNote.PDE.WeakDeriv.SobolevInftyLoc
import MathNote.PDE.WeakDeriv.SobolevInftyLocComplete
import MathNote.PDE.WeakDeriv.Ch05Examples
import MathNote.PDE.WeakDeriv.Ch05Def
import MathNote.PDE.WeakDeriv.Ch05Example2
import MathNote.PDE.WeakDeriv.Ch05Gamma
import MathNote.PDE.WeakDeriv.WkinftyNorm
import MathNote.PDE.WeakDeriv.W1inftyFull
import MathNote.PDE.WeakDeriv.LipBound
import MathNote.PDE.TimeCalculus.MoreCalculusDone
import MathNote.PDE.TimeCalculus.BetterSpaceMapHmClassMeas
import MathNote.PDE.TimeCalculus.AbstractCalculusTop
import MathNote.PDE.Tools.ScalarChainWkp
import MathNote.PDE.DifferenceQuotient.TranslateCompact
import MathNote.PDE.DifferenceQuotient.TangentialEstimate
import MathNote.PDE.Approximation.OrthogonalAffine
import MathNote.PDE.Extension.ExtensionBricks
import MathNote.PDE.Extension.GraphFlatten
import MathNote.PDE.Approximation.PartitionOfUnityFinite

/-!
# Evans《偏微分方程》第 5 章（Sobolev 空间）形式化总入口

对应 LaTeX：`LaTeX Project/MathNote/Partial Differential Equations(Evans)/contents/chapter-05.tex`，
即 `Chapter-05/section-01.tex` … `section-11.tex`。

## 章节对照

| 节 | LaTeX | Lean 文件 |
|---|---|---|
| §1 | `section-01.tex` H"older 空间 | `Holder.lean` |
| §2 | `section-02.tex` Sobolev 空间 | `WeakDeriv.lean`, `Sobolev.lean`, `WkpNorm.lean`, `Uniqueness.lean`, `MultiUniqueness.lean`, `Completeness.lean`, `Product.lean`, `MultiIndex.lean`, `SobolevBasic.lean` |
| §2 | 命题 5.6 的局部层（局部弱导数地基） | `WeakDerivOn.lean`, `WkpNormCompare.lean`, `SobolevInfty.lean`（全局度量）, `LocalFundLemma.lean`（局部基本引理）, `LocalUniqueness.lean`（迭代弱导数唯一性）, `WkpNormLoc.lean`（射流与局部半范数）, `SobolevInftyLoc.lean`（局部度量） |
| §3 | `section-03.tex` 逼近 | `Mollifier.lean`, `Approximation.lean`, `PartitionOfUnityFinite.lean`（紧集上的光滑单位分解，有限覆盖）, `CompositionSobolev.lean`, `CompositionLp.lean`, `SecondOrder.lean`, `FaDiBruno.lean`, `ChangeOfVariables.lean`, `Inequalities.lean` |
| §4 | `section-04.tex` 差商与扩张定理 | `DifferenceQuotient.lean`, `TangentialEstimate.lean`（平直边界附近的切向差商估计）, `Extension.lean`, `DifferenceQuotientW1p.lean` |
| §5 | `section-05.tex` 迹 | `Trace.lean`, `TraceKernel.lean`（核刻画及其下游，自 `Trace.lean` 迁出）, `TraceLayer.lean`, `TraceLayer2.lean`（带边界值项的板层估计）, `TraceACL.lean`（坐标卡法向 ACL 与板层估计） |
| §5 | 沿坐标方向的 ACL（迹核刻画的唯一新分析输入） | `NormalACL.lean` |
| §4 | 一维差商有界 ⇒ AC（Evans 5.8.2 一维情形） | `DqwAC.lean`, `DqwAC2.lean` |
| §5 | 边界测度工具（半空间散度定理、迹不等式） | `BoundaryTools.lean`, `AreaFormula.lean` |
| §5 | 图形区域上的 Gauss–Green（散度定理的可做情形） | `GraphGaussGreen.lean` |
| §6 | `section-06.tex` Sobolev 不等式 | `SobolevInequality.lean` |
| §7 | `section-07.tex` 紧性 | `Compactness.lean` |
| §8 | `section-08.tex` 附加课题 | `AdditionalTopics.lean`, `Hardy.lean`, `HardyGeneralP.lean` |
| §9 | `section-09.tex` 其他函数空间 | `OtherSpaces.lean`, `H1ZeroSpace.lean`, `H1ZeroTriple.lean`, `LpValuedMeasurable.lean`, `HmSpace.lean`, `HmSpaceClosed.lean`, `HmZeroVStar.lean`, `BetterSpaceMapAux.lean`, `BetterSpaceMapAssembly.lean`, `HmDerivLpTime.lean`, `HkSpace.lean`, `HkDensity.lean`, `HkGelfand.lean`, `HkGelfandLp.lean` |
| §8 | Fourier 刻画与 Sobolev 嵌入 / Sobolev 代数 | `Fourier.lean`, `FourierSobolev.lean`, `FourierAlgebra.lean` |
| §8.4 | 重写版 Fourier 变换方法（实数阶 `H^s`、`H^0=L²`、单调性、整数阶衔接） | `FourierHs.lean` |
| §8.4 | `lemma:多项式等价`（多重指标单项式平方和的双边估计，显式常数 `A_{n,k},B_{n,k}`） | `PolyEquiv.lean` |
| §8.4 | 定量部分：`eq:ch05-Fourier-求导交换`（多重指标）、弱导数代表与 `fsDist` 的 `L²` 对齐、`eq:Fourier-Hk-20`／`eq:ch05-整数阶-范数等价` 的常数 | `FourierHkQuant.lean` |
| §8.4 | ③ 的积分化：`‖D^αu‖_{L²} ≤ (2π)^{|α|}‖u‖_{H^k}`（`eq:ch05-整数阶-范数等价` 单侧，`L²` 层面） | `FourierHkNorm.lean` |
| §8.4 | ③ 反方向的砖块：`‖W‖²=(∫⁻‖⇑W‖ₑ²).toReal`、`∑_{listsLen m}∏= (∑)^m`、`∑_{listsLen k}‖sym‖²=(2π)^{2k}‖ξ‖^{2k}`、逐点下界 `∑_{listsUpTo k}‖b_is‖² ≥ 1/2^{k+2}` | `FourierHkReverse.lean` |
| §8.4 | ③ 反方向主定理：`‖u‖_{H^k} ≤ 2^{(k+2)/2}∑_{|α|≤k}‖D^αu‖_{L²}`（`eq:ch05-整数阶-范数等价` 反方向，`L²` 层面） | `FourierHkReverseMain.lean` |
| §8.4 | 定理 5.28 的 `L²` 版：`(1/√C_{n,k})‖u‖_{H^k} ≤ ‖(1+|y|^k)𝓕ₑu‖_{L²} ≤ √C_{n,k}‖u‖_{H^k}`，`u ∈ L²`、`u ∈ H^k`，常数恰为 `polyConstUnif n k`；含 `L²` 层面的 Evans 求导法则 `𝓕ₑ(D^αu) = (iy)^α𝓕ₑu` | `FourierEvansHkL2.lean` |
| §10 | `section-10.tex` 习题 | `Exercises.lean` |
| §11 | `section-11.tex`（空） | — |

进度与未完成项见 `Status.lean`。
-/