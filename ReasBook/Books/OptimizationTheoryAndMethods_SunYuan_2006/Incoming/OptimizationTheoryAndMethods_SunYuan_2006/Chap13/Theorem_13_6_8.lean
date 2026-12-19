/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_6_8
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped Matrix Matrix.Norms.L2Operator PowellYuan1364
namespace PowellYuanTrustRegionMethod
variable {m n : ℕ}
local notation "Pt" => EuclideanSpace ℝ (Fin n)
local notation "Ct" => EuclideanSpace ℝ (Fin m)
local notation "Jac" => Matrix (Fin n) (Fin m) ℝ
local notation "Hess" => Matrix (Fin n) (Fin n) ℝ
local notation "Run" => @ActualAlgorithmRun m n

-- S-111-L97
recall _root_.PowellYuanTrustRegionMethod.zero_direction_or_liminf_eq_zero_of_satisfiesAssumption1362 (method : @NoStep2Run m n) (h1362 : method.satisfiesAssumption1362)
    {s : method.toActualAlgorithmRun.Source h1362} (d : ActualAlgorithmRun.Regular s) :
    (∃ k : ℕ, 1 ≤ k ∧ method.direction k = 0) ∨
      Filter.liminf (fun k : ℕ ↦ method.projectedGradientResidualAt (k + 1)) atTop = 0

-- S-111-L128
recall _root_.PowellYuanTrustRegionMethod.finitelyTerminates_of_satisfiesAssumption1362 (method : Run) (h1362 : method.satisfiesAssumption1362)
    {s : method.Source h1362} (d : ActualAlgorithmRun.Regular s)
    (htol : 0 < method.tolerance) : method.finitelyTerminates

end PowellYuanTrustRegionMethod
end
