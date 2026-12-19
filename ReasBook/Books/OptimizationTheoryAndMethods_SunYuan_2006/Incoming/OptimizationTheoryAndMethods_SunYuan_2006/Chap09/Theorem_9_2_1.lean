/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_2_1
import Mathlib.Tactic.Recall

open Matrix
noncomputable section
namespace QuadraticProgram
variable {n me mi : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "EqMultiplier" => EuclideanSpace ℝ (Fin me)
local notation "IneqMultiplier" => EuclideanSpace ℝ (Fin mi)
local notation "pointEquiv" => EuclideanSpace.equiv (Fin n) ℝ
local notation "Multiplier" => QuadraticProgram.Multiplier me mi
open scoped QuadraticProgram

-- S-069-L93
recall _root_.QuadraticProgram.lagrangian_eq (P : QuadraticProgram n me mi) (x : Point) (mult : Multiplier) :
    ℒ[P] x mult =
      P.objective x - dotProduct mult.1 (P.Aeq.mulVec x - P.beq) -
        dotProduct mult.2 (P.Aineq.mulVec x - P.bineq)

-- S-069-L183
recall _root_.QuadraticProgram.primalSolution_iff_dualSolution (P : QuadraticProgram n me mi)
    (hG : P.G.PosDef)
    {xStar : Point}
    (hxStar : xStar ∈ P.feasibleSet) :
    IsMinOn P.objective P.feasibleSet xStar ↔
      ∃ dualStar : DualVariable P,
        dualStar.y = P.G.mulVec xStar ∧ P.IsDualSolution hG dualStar

end QuadraticProgram
end
