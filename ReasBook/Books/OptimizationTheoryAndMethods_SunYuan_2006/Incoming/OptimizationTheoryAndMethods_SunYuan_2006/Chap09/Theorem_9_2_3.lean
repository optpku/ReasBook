/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_2_3
import Mathlib.Tactic.Recall

noncomputable section
namespace QuadraticProgram
variable {n me mi : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "Multiplier" => QuadraticProgram.Multiplier me mi
open scoped QuadraticProgram

-- S-071-L81
recall _root_.QuadraticProgram.isMinOn_iff_exists_isSaddlePair_of_posDef (P : QuadraticProgram n me mi) (xStar : Point) (hG : P.G.PosDef)
    (hxStar : xStar ∈ P.feasibleSet) :
    IsMinOn P.objective P.feasibleSet xStar ↔
      ∃ multStar : Multiplier, P.IsSaddlePair xStar multStar

end QuadraticProgram
end
