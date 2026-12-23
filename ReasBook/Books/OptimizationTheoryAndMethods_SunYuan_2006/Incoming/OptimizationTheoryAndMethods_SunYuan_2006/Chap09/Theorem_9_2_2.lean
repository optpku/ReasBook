/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_2_2
import Mathlib.Tactic.Recall

noncomputable section
namespace QuadraticProgram
variable {n me mi : ℕ}

-- S-070-L22
recall _root_.QuadraticProgram.primalInfeasible_iff_dualUnboundedAbove (P : QuadraticProgram n me mi) (hG : P.G.PosDef) :
    P.feasibleSet = ∅ ↔ ¬ BddAbove ((P.dualObjective hG) '' P.dualFeasibleSet)

end QuadraticProgram
end
