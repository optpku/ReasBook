/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_4_4
import Mathlib.Tactic.Recall

open Matrix
noncomputable section
section Chapter09Theorem944
variable {n me mi : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "pointEquiv" => EuclideanSpace.equiv (Fin n) ℝ
namespace QuadraticProgram

-- S-072-L85
recall _root_.QuadraticProgram.isKKTPoint_of_terminatedSolvedStage (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1) {k : ℕ}
    (hterm : A.terminatedAt k)
    (hstage :
      ActiveSetMethod.SolvedStage
        P
        (A.x k)
        (A.workingSet k)
        (A.workingSet (k + 1))
        (A.direction k)
        (A.x (k + 1))
        (A.stepSize k)
        (A.eqMultiplier k)
        (A.ineqMultiplier k)
        (A.enteringIndex k)
        (A.leavingIndex k)) :
    P.toConstrainedOptimizationProblem.IsKKTPoint
      (pointEquiv (A.x k))
      (multiplierVector (A.eqMultiplier k, A.ineqMultiplier k))

-- S-072-L101
recall _root_.QuadraticProgram.finiteKKT_or_unboundedBelow_of_activeConstraintLinIndep (P : QuadraticProgram n me mi) {x1 : Point} (A : ActiveSetMethod.Run P x1)
    (hG : P.G.PosSemidef)
    (hlin :
      ∀ k : ℕ,
        A.active k →
        LinearIndepOn ℝ
          (fun i : Fin (me + mi) ↦
            gradient (P.toConstrainedOptimizationProblem.euclideanConstraint i) (A.x k))
          (P.toConstrainedOptimizationProblem.activeConstraintIndexSet (pointEquiv (A.x k)))) :
    (∃ k : ℕ,
      A.terminatedAt k ∧
        P.toConstrainedOptimizationProblem.IsKKTPoint
          (pointEquiv (A.x k))
          (multiplierVector (A.eqMultiplier k, A.ineqMultiplier k))) ∨
      ¬ BddBelow (P.objective '' P.feasibleSet)

end QuadraticProgram
end Chapter09Theorem944
end
