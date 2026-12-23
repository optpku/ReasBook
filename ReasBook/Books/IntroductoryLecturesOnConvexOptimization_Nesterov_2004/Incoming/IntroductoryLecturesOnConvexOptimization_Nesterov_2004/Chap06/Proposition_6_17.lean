/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_32
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_16
import ReasLib.Optimization.ContinuousLocation.OperatorNorm

open scoped BigOperators SeminormOperatorNorm

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_17.lean
Proposition 6.17. The supremum of the signed weighted pairing over ambient unit vectors and
weighted-dual unit tuples equals the square root of the total population weight.
-/
#check (_root_.ContinuousLocation.sSup_pairing_unitSpheres_eq_sqrt_totalPopulation :
  ∀ {ι : Type v} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    [FiniteDimensional ℝ E] [Nontrivial E] (weights : ContinuousLocationWeights ι),
    sSup ((fun xu : E × (ι → E) ↦ ∑ j, (weights j : ℝ) * inner ℝ (xu.2 j) xu.1) ''
      Set.prod (Metric.sphere (0 : E) 1) {u | continuousLocationDualTupleNorm E weights u = 1}) =
      Real.sqrt (continuousLocationTotalPopulation weights))

/- In the Hilbert product realization, the corresponding induced operator norm uses the ambient
norm on the source and the dual of the weighted pullback seminorm on the target. -/
#check (_root_.ContinuousLocation.primalDualOperatorNorm_eq_sqrt_totalPopulation :
  ∀ {ι : Type v} {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    [FiniteDimensional ℝ E] [Nontrivial E] (weights : ContinuousLocationWeights ι),
    ‖(ContinuousLocation.smoothingMapPiLp E weights).toLinearMap‖[
      normSeminorm ℝ E ⇀ ContinuousLocation.dualTupleSeminorm E weights,*] =
      Real.sqrt (continuousLocationTotalPopulation weights))
