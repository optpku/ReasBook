/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Corollary_10_2_6
import Mathlib.Tactic.Recall

open Filter
open StandardPenaltyProblem
section
variable {n m : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
namespace SimplePenaltyFunctionMethod

-- S-073-L94
recall _root_.SimplePenaltyFunctionMethod.minimalViolationSet_eq_feasibleSet (method : SimplePenaltyFunctionMethod n m)
    (hfeasible : Set.Nonempty method.problem.feasibleSet)
    (_hNoTerminate : method.doesNotTerminateFinitely) :
    method.problem.minimalViolationSet = method.problem.feasibleSet

-- S-073-L110
recall _root_.SimplePenaltyFunctionMethod.accumulationPoint_solvesOriginalProblem_of_doesNotTerminateFinitely (method : SimplePenaltyFunctionMethod n m)
    (hfeasible : Set.Nonempty method.problem.feasibleSet)
    (hNoTerminate : method.doesNotTerminateFinitely)
    (hSource : method.AccumulationPointHypotheses)
    {xStar : Point} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    xStar ∈ method.problem.feasibleSet ∧
      IsMinOn method.problem.objective method.problem.feasibleSet xStar

end SimplePenaltyFunctionMethod
end

open Filter
open StandardPenaltyProblem
section
variable {n m : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)

-- S-073-L143
recall _root_.finiteTermination_or_accumulationPoint_solvesProblem (method : SimplePenaltyFunctionMethod n m)
    (hfeasible : Set.Nonempty method.problem.feasibleSet)
    (hSource : method.AccumulationPointHypotheses) :
    method.FiniteTerminationCertificate
    ∨
      ∀ {xStar : Point} {φ : ℕ → ℕ},
        StrictMono φ →
        Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar) →
        xStar ∈ method.problem.feasibleSet ∧
          IsMinOn method.problem.objective method.problem.feasibleSet xStar

end
