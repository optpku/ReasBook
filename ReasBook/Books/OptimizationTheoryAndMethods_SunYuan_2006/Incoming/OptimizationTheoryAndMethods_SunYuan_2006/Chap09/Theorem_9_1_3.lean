/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_1_3
import Mathlib.Tactic.Recall

noncomputable section
section Chapter09Theorem913
variable {n me mi : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "pointEquiv" => EuclideanSpace.equiv (Fin n) ℝ
namespace QuadraticProgram
universe u

-- S-068-L55
recall _root_.QuadraticProgram.isLocalMinOn_iff_exists_isKKTPoint_with_secondOrderNecessaryCondition (P : QuadraticProgram n me mi) (xStar : Point)
    (hxStar : xStar ∈ P.feasibleSet) :
    IsLocalMinOn P.objective P.feasibleSet xStar ↔
      ∃ lamStar : Fin (me + mi) → ℝ,
        P.toConstrainedOptimizationProblem.IsKKTPoint (pointEquiv xStar) lamStar ∧
          P.HasSecondOrderNecessaryCondition xStar lamStar

end QuadraticProgram
end Chapter09Theorem913
end
