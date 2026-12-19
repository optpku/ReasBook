/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.ContinuousLocation

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Text_6_1_4_2_Population_Interpretation.lean
Text 6 1 4 2 Population Interpretation. In a nontrivial real normed space, the supremum
`D₂` of the dual prox-function `d₂` on the coordinatewise unit ball `Q₂` equals half the
total population weight `P = ∑ j, m_j`.
-/
#check (@_root_.ContinuousLocation.dualProxSup_eq_half_totalPopulation :
  ∀ {ι : Type u} [Fintype ι] (E : Type v) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (weights : ContinuousLocationWeights ι),
    ContinuousLocation.dualProxSup E weights = continuousLocationTotalPopulation weights / 2)
