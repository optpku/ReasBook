/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3
import Mathlib.Tactic.Recall

open Filter
noncomputable section
section Chapter12Theorem1223
variable {n m : ℕ}

-- S-097-L188
recall _root_.wilsonHanPowell_accumulationPoint_isKKTPoint (problem : EqualityConstrainedProblem n m)
    (method : WilsonHanPowellMethod n m)
    (hMethod : method.IsFor problem)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hHessianBounds : method.HasUniformHessianBounds)
    (lam : ℕ → WilsonHanPowellMultiplier m)
    (hSearchMultiplierBound : method.IsBoundedSearchMultiplierSequence lam)
    {xStar : WilsonHanPowellPoint n}
    (hxStar : method.IsAccumulationPointOfGeneratedIterates xStar) :
    ∃ lamStar : WilsonHanPowellMultiplier m, problem.IsKKTPoint xStar lamStar

end Chapter12Theorem1223
end
