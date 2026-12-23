/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_3_6
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section Chapter05Theorem536
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- S-035-L187
#check @_root_.bfgsWithWolfePowell_tendsto_to_minimizer
example (f : Point → ℝ) (D : Set Point)
    (A : GeneralQuasiNewtonMethod f)
    (hA : A.HessianBFGSOn D)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : Point) (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar) :
    Tendsto A atTop (nhds xStar) := by
  apply _root_.bfgsWithWolfePowell_tendsto_to_minimizer <;> assumption

end Chapter05Theorem536
end
