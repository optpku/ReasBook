/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_3_4
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section
variable {Point : Type*} {ι : Type*} [Fintype ι]

-- S-075-L174
recall _root_.interiorPointPenaltyFunctionMethod_terminatesFinitely (method : InteriorPointPenaltyFunctionMethod Point ι)
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hTolerance : 0 < method.tolerance)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet)) :
    method.terminatesFinitely

end
end

noncomputable section
open Filter
section
variable {Point : Type*} {ι : Type*} [Fintype ι]
namespace InteriorPointPenaltyFunctionMethod

-- S-075-L185
recall _root_.InteriorPointPenaltyFunctionMethod.barrierTerm_tendsto_zero_of_lower_bound (method : InteriorPointPenaltyFunctionMethod Point ι)
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hNoTerminate : method.doesNotTerminateFinitely)
    {b : ℝ} (hb : ∀ᶠ k : ℕ in atTop, ∀ i,
      b ≤ method.barrier (method.constraint i (method.iterate (k + 1)))) (i : ι) :
    Tendsto (method.barrierTermAt i) atTop (nhds 0)

#check @interiorPointPenaltyFunctionMethod_barrierBudgetAt_tendsto_zero
#check @InteriorPointPenaltyFunctionMethod.barrierTerm_tendsto_zero_of_bounded_constraints

end InteriorPointPenaltyFunctionMethod
end
end

noncomputable section
open Filter
section
variable {Point : Type*} {ι : Type*} [Fintype ι]

-- S-075-L200
recall _root_.InteriorPointPenaltyFunctionMethod.objectiveValueAt_tendsto_strictFeasibleObjectiveInfimum (method : InteriorPointPenaltyFunctionMethod Point ι)
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hNoTerminate : method.doesNotTerminateFinitely) :
    Tendsto
      (fun k : ℕ ↦ method.objectiveValueAt (k + 1))
      atTop
      (nhds method.toInteriorPointPenaltyProblem.strictFeasibleObjectiveInfimum)

end
end

noncomputable section
open Filter
section
variable {Point : Type*} {ι : Type*} [Fintype ι]
namespace InteriorPointPenaltyFunctionMethod

-- S-075-L218
recall _root_.InteriorPointPenaltyFunctionMethod.accumulationPoint_solvesProblem_of_dense {n m : ℕ}
    (method : InteriorPointPenaltyFunctionMethod (EuclideanSpace ℝ (Fin n)) (Fin m))
    (hIterateSuccMemStrictFeasibleSet :
      ∀ k : ℕ, 1 ≤ k → method.active k →
        method.iterate (k + 1) ∈ method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hConstraintContinuous : ∀ i : Fin m, Continuous (method.constraint i))
    (hObjectiveContinuous : Continuous method.objective)
    (hBoundedBelow :
      BddBelow (method.objective '' method.toInteriorPointPenaltyProblem.feasibleSet))
    (hdense : method.toInteriorPointPenaltyProblem.feasibleSet ⊆
      closure method.toInteriorPointPenaltyProblem.strictFeasibleSet)
    (hNoTerminate : method.doesNotTerminateFinitely)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    xStar ∈ method.toInteriorPointPenaltyProblem.feasibleSet ∧
      IsMinOn method.objective method.toInteriorPointPenaltyProblem.feasibleSet xStar

#check @InteriorPointPenaltyFunctionMethod.accumulationPoint_solvesProblem_spec

end InteriorPointPenaltyFunctionMethod
end
end
