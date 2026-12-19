/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_14
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped Matrix.Norms.L2Operator
section Chapter05Theorem5414
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- S-036-L105
recall _root_.broydenRankOneInverse_qSuperlinearConvergence_of_small_initial_pair (D : Set Point) (F : Point → Point)
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 H0,
      ‖x0 - hF.xStar‖ < ε →
      ‖H0 - fderivInverseMatrix F hF.xStar‖ < δ →
      ∀ x : ℕ → Point, ∀ H : ℕ → MatrixN,
        IsGeneratedBroydenRankOneInverseIteration F x0 H0 x H →
          IsWellDefinedBroydenRankOneInverseIteration D F x0 H0 x H ∧
            HasQSuperlinearConvergenceTo x hF.xStar

end Chapter05Theorem5414
end
