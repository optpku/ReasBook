/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_1_2
import Mathlib.Tactic.Recall

noncomputable section
section
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
variable {G : (Matrix (Fin n) (Fin n) ℝ)} {b : (EuclideanSpace ℝ (Fin n))} {c : ℝ}
local notation "f" => quadraticObjective G b c

-- S-030-L95
recall _root_.sr1TerminalMatrix_eq_inv_of_linearIndependent_steps (A : GeneralQuasiNewtonMethod f)
    (hSR1 : A.IsSR1Run)
    (hPosDef : G.PosDef)
    (hGenerated : A.GeneratedThrough n)
    (hstep : LinearIndependent ℝ (fun k : Fin n ↦ broydenStep A k)) :
    A.matrix n = G⁻¹

end
end
