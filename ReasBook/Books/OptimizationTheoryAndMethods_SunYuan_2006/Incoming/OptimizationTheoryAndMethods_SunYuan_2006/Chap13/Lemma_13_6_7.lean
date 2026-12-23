/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_6_7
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

-- S-106-L50
recall _root_.PowellYuanTrustRegionMethod.tendsto_radius_zero_of_not_finitelyTerminates (method : Run)
    (h1362 : method.satisfiesAssumption1362)
    {s : method.Source h1362} (d : ActualAlgorithmRun.Regular s)
    (htol : 0 < method.tolerance) (hNoTerminate : ¬ method.finitelyTerminates) :
    Tendsto (fun k : ℕ ↦ method.radius (k + 1)) atTop (nhds 0)

-- S-106-L63
recall _root_.PowellYuanTrustRegionMethod.tendsto_constraintResidualNorm_zero_of_not_finitelyTerminates (method : Run)
    (h1362 : method.satisfiesAssumption1362)
    {s : method.Source h1362} (d : ActualAlgorithmRun.Regular s)
    (htol : 0 < method.tolerance) (hNoTerminate : ¬ method.finitelyTerminates) :
    Tendsto (fun k : ℕ ↦ ‖method.constraintResidual (k + 1)‖) atTop (nhds 0)

end PowellYuanTrustRegionMethod
end
