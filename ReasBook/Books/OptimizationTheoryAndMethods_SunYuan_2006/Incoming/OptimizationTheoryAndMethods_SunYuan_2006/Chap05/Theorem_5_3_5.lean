/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_3_5
import Mathlib.Tactic.Recall

noncomputable section
open Filter
section Chapter05Theorem535
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
namespace DfpMethod

-- S-034-L78
recall _root_.DfpMethod.x_mem_levelSet {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {A : DfpMethod f}
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (k : ℕ) :
    A k ∈ quasiNewtonLevelSet f A.x0

-- S-034-L105
recall _root_.DfpMethod.generatedThrough {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {A : DfpMethod f}
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    {k : ℕ}
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (hk : A.ε < ‖A.g k‖) :
    A.GeneratedThrough (k + 1)

-- S-034-L119
recall _root_.DfpMethod.secant_curvature_pos {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {D : Set (EuclideanSpace ℝ (Fin n))}
    {A : DfpMethod f}
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    {k : ℕ}
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (hk : A.ε < ‖A.g k‖) :
    0 < dotProduct (A (k + 1) - A k) (A.g (k + 1) - A.g k)

end DfpMethod
end Chapter05Theorem535
end

noncomputable section
open Filter
section Chapter05Theorem535
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)

-- S-034-L202
recall _root_.dfpWithExactLineSearch_tendsto_to_minimizer {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ) (D : Set (EuclideanSpace ℝ (Fin n)))
    (A : DfpMethod f)
    (hExactLineSearch : A.toGeneralQuasiNewtonMethod.HasExactLineSearchOnNonnegativeRay)
    (hε : A.ε = 0)
    (h_assumption : HasQuasiNewtonGlobalConvergenceAssumptions D f A.x0)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hxStar : IsMinOn f (quasiNewtonLevelSet f A.x0) xStar) :
    Tendsto A atTop (nhds xStar)

end Chapter05Theorem535
end
