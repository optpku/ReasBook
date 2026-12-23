/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter08.Theorem_8_2_11
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section Chapter08Theorem8211
variable {n m : ℕ} {E I : Set (Fin m)}
local notation "Point" => Fin n → ℝ
local notation "EPoint" => EuclideanSpace ℝ (Fin n)
namespace ConstrainedOptimizationProblem

-- S-061-L30
recall _root_.ConstrainedOptimizationProblem.constraintQualificationAt_of_licqAt_of_inactive
    (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (hxStar : xStar ∈ problem)
    (hi : problem.InactiveFeasibleNear xStar)
    (ha : ∀ i ∈ problem.activeConstraintIndexSet xStar,
      HasStrictFDerivAt (problem.euclideanConstraint i)
        (fderiv ℝ (problem.euclideanConstraint i) (WithLp.toLp 2 xStar))
        (WithLp.toLp 2 xStar))
    (h_licq : problem.LicqAt xStar) :
    problem.ConstraintQualificationAt xStar

-- The familiar differentiability conditions imply this local formulation.
recall _root_.ConstrainedOptimizationProblem.constraintQualificationAt_of_licqAt (problem : ConstrainedOptimizationProblem n m E I) (xStar : Point)
    (hxStar : xStar ∈ problem)
    (h_constraints : problem.HasConstraintGradientsAt xStar)
    (h_activeConstraintContDiff : problem.HasActiveConstraintContDiffAt xStar)
    (h_licq : problem.LicqAt xStar)
    : problem.ConstraintQualificationAt xStar

end ConstrainedOptimizationProblem
end Chapter08Theorem8211
end
