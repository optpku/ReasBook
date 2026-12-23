/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_5_1
import ReasLib.Optimization.Algorithms.Subgradient.Conjugate

/- This namespace belongs to the legacy conjugacy formulation. The separate
`MinimumNormConjugateSubgradientMethod` above retains the textbook's Step 2. -/

noncomputable abbrev conjugateSubgradientDirectionCombination {n : ℕ} :=
  @ConjugateSubgradientMethod.directionCombination n

alias conjugateSubgradientDirectionCombination_eq :=
  ConjugateSubgradientMethod.directionCombination_eq

namespace ConjugateSubgradientMethod

alias direction_eq_conjugateSubgradientDirectionCombination := direction_eq_combination
alias subgradient_conjugate_to_retained_direction := inner_subgradient_direction_eq_zero

end ConjugateSubgradientMethod
