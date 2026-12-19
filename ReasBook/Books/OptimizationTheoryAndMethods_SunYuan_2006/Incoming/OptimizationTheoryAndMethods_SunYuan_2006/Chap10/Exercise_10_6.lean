/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_1_extra_1
import Mathlib.Analysis.SpecialFunctions.Exp
import ReasLib.Optimization.Constraints.MixedPenalty

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Exercise_10_6.lean
In the penalty-function formulation of Definition 10.1, `(10.1.10)`, the scalar choice
`h(c) = exp c` fails the required normalization `h 0 = 0`. On the one-dimensional
constraint space, its coordinate form `c ↦ exp (c 0)` takes the value one at zero.
-/
#check (_root_.ReasLib.Optimization.Constraints.MixedPenalty.not_exists_penaltyTerm_eq_exp :
  {n : ℕ} → (problem : StandardPenaltyProblem n 1) →
    ¬ ∃ P : ReasLib.Optimization.Constraints.MixedPenalty problem,
      ReasLib.Optimization.Constraints.MixedPenalty.penaltyTerm P = (fun c : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (c 0)))
