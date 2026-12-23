/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_6_extra_1
import ReasLib.Optimization.Constraints.ExactPenalty

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Lemma_10_6_3.lean
Chapter 10, Lemma 10.6.3.
-/
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.isMinOn_objective_of_isMinOn_nonsmoothExactPenalty :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m) (h : EuclideanSpace ℝ (Fin m) → ℝ)
    {σ : ℝ} (hσ : 0 ≤ σ) (xσ : EuclideanSpace ℝ (Fin n))
    (hxσ : IsMinOn (problem.nonsmoothExactPenalty h σ) Set.univ xσ),
    IsMinOn problem.objective
      (problem.nonsmoothExactPenaltySublevelSet h (h (c⁽-⁾[problem] xσ))) xσ)
