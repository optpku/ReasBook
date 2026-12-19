/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter11.Theorem_11_3_3
import Mathlib.Tactic.Recall

open Filter
open scoped Matrix.Norms.Frobenius
noncomputable section
namespace GeneralizedReducedGradientMethod
variable {a b : ℕ}
local notation "Point" => (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
local notation "Method" => @_root_.GeneralizedReducedGradientMethod a b

-- S-082-L49
recall _root_.GeneralizedReducedGradientMethod.tendsto_reducedGradientNorm_zero_or_objective_tendsto_atBot_of_step3 (A : Method)
    (hf : ContDiff ℝ 2 A.objective) (hc : ContDiff ℝ 2 A.constraint)
    (hm : A.feasibleSetEncodesConstraintZeroSet)
    (hi : A.toRun.uniformlyBoundedBasicJacobianInverse)
    (hb : ¬ Tendsto (fun k => A.objective (A.iterate k)) atTop atBot →
      Bornology.IsBounded (Set.range A.iterate))
    (h1136 : A.initialStepRatioTendsToZero)
    (h1137 : A.toRun.initialStepSizeOverReducedGradientNormPartialSumsDiverge)
    (ha : ∀ k, 1 ≤ k → A.active k) :
    Tendsto (fun k => ‖A.reducedGradient k‖) atTop (nhds 0) ∨
      Tendsto (fun k => A.objective (A.iterate k)) atTop atBot

#check @GeneralizedReducedGradientMethod.tendsto_reducedGradientNorm_zero_of_bounded
#check @GeneralizedReducedGradientMethod.eventually_accepts_first_correction

end GeneralizedReducedGradientMethod
end
