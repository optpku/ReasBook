/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Exercise_9_3
import Mathlib.Tactic.Recall

noncomputable section
namespace QuadraticProgram
variable {n me mi : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
open scoped QuadraticProgram

-- S-063-L43
#check @_root_.QuadraticProgram.dualObjective_eq_sInf_lagrangian_of_stationarity
example (P : QuadraticProgram n me mi) (hG : P.G.PosDef) (dual : DualVariable P)
    (hstationarity : P.SatisfiesDualStationarity dual) :
    P.dualObjective hG dual =
      sInf (Set.range fun x : Point ↦ ℒ[P] x (dual.eqMultiplier, dual.ineqMultiplier)) := by
  apply _root_.QuadraticProgram.dualObjective_eq_sInf_lagrangian_of_stationarity <;> assumption

end QuadraticProgram
end
