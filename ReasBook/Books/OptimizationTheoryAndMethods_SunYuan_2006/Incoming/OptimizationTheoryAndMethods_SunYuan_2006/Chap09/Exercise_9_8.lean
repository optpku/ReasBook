/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Exercise_9_8
import Mathlib.Tactic.Recall

open Matrix
noncomputable section
local notation "Point" => EuclideanSpace ℝ (Fin 2)

-- S-064-L72
#check @_root_.chapter09Exercise98_objective_apply
example (x : Point) :
    chapter09Exercise98Problem.objective x =
      dotProduct chapter09Exercise98LinearTerm x +
        (1 / 2 : ℝ) * dotProduct x (chapter09Exercise98Hessian.mulVec x) := by
  apply _root_.chapter09Exercise98_objective_apply <;> assumption

-- S-064-L77
#check @_root_.chapter09Exercise98_mem_feasibleSet_iff
example (x : Point) :
    x ∈ chapter09Exercise98Problem.feasibleSet ↔ x 0 + x 1 = 1 := by
  apply _root_.chapter09Exercise98_mem_feasibleSet_iff <;> assumption

-- S-064-L91
#check @_root_.chapter09Exercise98_eq_parametrization_of_mem_feasibleSet
example (x : Point) (hx : x ∈ chapter09Exercise98Problem.feasibleSet) :
    x = chapter09Exercise98Parametrization (x 0) := by
  apply _root_.chapter09Exercise98_eq_parametrization_of_mem_feasibleSet <;> assumption

-- S-064-L97
#check @_root_.chapter09Exercise98_objective_eq_reducedObjective
example (t : ℝ) :
    chapter09Exercise98Problem.objective (chapter09Exercise98Parametrization t) =
      (1 / 2 : ℝ) * t ^ (2 : ℕ) + 1 := by
  apply _root_.chapter09Exercise98_objective_eq_reducedObjective <;> assumption

-- S-064-L106
#check @_root_.chapter09Exercise98_isMinOn
example :
    IsMinOn
      chapter09Exercise98Problem.objective
      chapter09Exercise98Problem.feasibleSet
      chapter09Exercise98Optimizer := by
  apply _root_.chapter09Exercise98_isMinOn <;> assumption

-- S-064-L111
#check @_root_.chapter09Exercise98_optimalValue
example :
    chapter09Exercise98Problem.objective chapter09Exercise98Optimizer = 1 := by
  apply _root_.chapter09Exercise98_optimalValue <;> assumption

end
