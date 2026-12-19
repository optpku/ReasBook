/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_2
import Mathlib.Tactic.Recall

open Filter
open scoped Matrix.Norms.Elementwise
noncomputable section
section
variable {n m : ℕ}

-- S-093-L231
recall _root_.lagrangeNewtonMethod_accumulationPoint_isRoot (problem : EqualityConstrainedProblem n m)
    (method :
      _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
    (hMethod :
      method.IsFor problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hBoundedInverse :
      method.HasUniformlyBoundedSourceKKTInverse problem
        (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
    {xStar : LagrangeNewtonPoint n}
    {lamStar : LagrangeNewtonMultiplier m}
    {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hAccumulation :
      Tendsto
        (fun k : ℕ ↦ method.sourcePrimalDualIterate (φ k + 1))
        atTop
        (nhds (xStar, lamStar))) :
    IsLagrangeNewtonRoot problem xStar lamStar

end
end
