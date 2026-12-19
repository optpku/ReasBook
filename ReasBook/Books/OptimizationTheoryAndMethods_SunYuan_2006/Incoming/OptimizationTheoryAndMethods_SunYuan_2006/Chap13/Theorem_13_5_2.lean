/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_5_2
import Mathlib.Tactic.Recall

noncomputable section
section
variable {m n : ℕ}
local notation "StepVector" => EuclideanSpace ℝ (Fin n)
local notation "ConstraintVector" => EuclideanSpace ℝ (Fin m)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "JacobianMatrix" => Matrix (Fin n) (Fin m) ℝ

-- S-110-L55
#check @_root_.cdtGlobalSolution_of_optimalityPair_and_posSemidef
example {B : MatrixN} {g : StepVector} {A : JacobianMatrix} {c : ConstraintVector}
    {Δ ξ : ℝ} {dStar : StepVector} {lambdaStar muStar : ℝ}
    (hFeasible : dStar ∈ cdtFeasibleSet Δ ξ c A)
    (hOptimality : IsCdtOptimalityPair B g A c Δ ξ dStar lambdaStar muStar)
    (hPosSemidef : (cdtShiftedHessian B A lambdaStar muStar).PosSemidef) :
    IsCdtSolution B g A c Δ ξ dStar := by
  apply _root_.cdtGlobalSolution_of_optimalityPair_and_posSemidef <;> assumption

end
end
