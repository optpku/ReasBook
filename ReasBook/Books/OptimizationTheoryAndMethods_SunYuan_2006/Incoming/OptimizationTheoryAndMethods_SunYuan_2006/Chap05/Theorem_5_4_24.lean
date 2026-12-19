/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_24
import Mathlib.Tactic.Recall

open Filter Topology RestrictedBroydenAmbient Matrix QuasiNewton.Broyden
open scoped RealInnerProductSpace Matrix.Norms.L2Operator
noncomputable section
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "M" => Matrix (Fin n) (Fin n) ℝ
variable {D : Set (Point n)} {f : Point n → ℝ}
open RestrictedBroydenAnalysis

-- S-042-L32
recall _root_.RestrictedBroydenRun.convergesQSuperlinearly_of_exactLineSearch_local (f : Point n → ℝ) (D : Set (Point n))
    (h : HasRestrictedBroydenLocalSuperlinearAssumptions D f)
    (A : RestrictedBroydenRun D f)
    (hstart : lowerLevelSetOn D f (A 0) ⊆ Metric.ball h.xStar h.ε)
    (hB : A.B0.PosDef)
    (he : (A.toGeneralQuasiNewtonMethod
      (A.matrices_posDef_of_initial_posDef hB)).HasExactLineSearchOnNonnegativeRay) :
    A.ConvergesQSuperlinearlyTo h.xStar

end
