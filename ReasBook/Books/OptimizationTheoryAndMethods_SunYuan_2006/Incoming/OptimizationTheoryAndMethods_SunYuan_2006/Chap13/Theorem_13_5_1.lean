/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_5_1.ZeroRadius
import Mathlib.Tactic.Recall

open Matrix
noncomputable section
variable {m n : ℕ}

-- Under (13.5.10) there is just one obstruction, namely a zero radius
-- with nonzero linear term. See also cdt_zero_radius_no_multipliers.
-- S-109-L154
recall _root_.existsCdtOptimalityMultipliers_iff {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} (hB : B.IsSymm)
    (hConstraintQualification : cdtXiMin Δ c A < ξ)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar) :
    (∃ a b : ℝ, IsCdtOptimalityPair B g A c Δ ξ dStar a b) ↔ 0 < Δ ∨ g = 0

-- S-109-L169
recall _root_.cdtShiftedHessianHasAtMostOneNegativeEigenvalue_of_unique {B : MatrixN n} {g : StepVector n} {A : JacobianMatrix n m} {c : ConstraintVector m}
    {Δ ξ : ℝ} {dStar : StepVector n} {lambdaStar muStar : ℝ} (hB : B.IsSymm)
    (hConstraintQualification : cdtXiMin Δ c A < ξ)
    (hSolution : IsCdtSolution B g A c Δ ξ dStar)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hUnique :
      ∀ {lambda mu},
        IsCdtOptimalityPair B g A c Δ ξ dStar lambda mu →
          lambda = lambdaStar ∧ mu = muStar) :
    (cdtShiftedHessian B A lambdaStar muStar).HasAtMostOneNegativeEigenvalue

end
