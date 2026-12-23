/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_1_1
import Mathlib.Tactic.Recall

noncomputable section
section Chapter09Theorem911
variable {n me mi : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
namespace QuadraticProgram

-- S-066-L29
recall _root_.QuadraticProgram.toConstrainedOptimizationProblem_differentiableAt_objective (P : QuadraticProgram n me mi) (xStar : Point) :
    DifferentiableAt ℝ P.toConstrainedOptimizationProblem.objective
      ((EuclideanSpace.equiv (Fin n) ℝ) xStar)

-- S-066-L37
recall _root_.QuadraticProgram.toConstrainedOptimizationProblem_hasConstraintGradientsAt (P : QuadraticProgram n me mi) (xStar : Point) :
    P.toConstrainedOptimizationProblem.HasConstraintGradientsAt
      ((EuclideanSpace.equiv (Fin n) ℝ) xStar)

-- S-066-L45
recall _root_.QuadraticProgram.toConstrainedOptimizationProblem_contDiffAt_objective (P : QuadraticProgram n me mi) (xStar : Point) :
    ContDiffAt ℝ 2 P.toConstrainedOptimizationProblem.objective
      ((EuclideanSpace.equiv (Fin n) ℝ) xStar)

-- S-066-L54
recall _root_.QuadraticProgram.toConstrainedOptimizationProblem_contDiffAt_constraint (P : QuadraticProgram n me mi) (xStar : Point) :
    ∀ i : Fin (me + mi),
      ContDiffAt ℝ 2 (P.toConstrainedOptimizationProblem.constraint i)
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar)

-- S-066-L63
recall _root_.QuadraticProgram.toConstrainedOptimizationProblem_constraintQualificationAt (P : QuadraticProgram n me mi) (xStar : Point)
    (hxStar : xStar ∈ P.feasibleSet) :
    P.toConstrainedOptimizationProblem.ConstraintQualificationAt
      ((EuclideanSpace.equiv (Fin n) ℝ) xStar)

-- S-066-L73
recall _root_.QuadraticProgram.toConstrainedOptimizationProblem_lagrangianHessianQuadratic_eq (P : QuadraticProgram n me mi) (xStar : Point) (lamStar : Fin (me + mi) → ℝ) (d : Point) :
    P.toConstrainedOptimizationProblem.lagrangianHessianQuadratic
        ((EuclideanSpace.equiv (Fin n) ℝ) xStar) lamStar
        ((EuclideanSpace.equiv (Fin n) ℝ) d) =
      inner ℝ d (Matrix.toEuclideanLin P.G d)

-- S-066-L135
recall _root_.QuadraticProgram.exists_isKKTPoint_with_secondOrderNecessaryCondition (P : QuadraticProgram n me mi) (xStar : Point)
    (hxStar : xStar ∈ P.feasibleSet)
    (hLocalMin : IsLocalMinOn P.objective P.feasibleSet xStar) :
    ∃ lamStar : Fin (me + mi) → ℝ,
      P.toConstrainedOptimizationProblem.IsKKTPoint
          ((EuclideanSpace.equiv (Fin n) ℝ) xStar) lamStar ∧
        P.HasSecondOrderNecessaryCondition xStar lamStar

end QuadraticProgram
end Chapter09Theorem911
end
