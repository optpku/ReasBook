/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Corollary_12_3_4

noncomputable section

open Filter

variable {n m : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "Multiplier" => EuclideanSpace ℝ (Fin m)
local notation "∇" => @gradient ℝ Point _ _ _ _


/-- Exercise 12.3 asks for Corollary 12.3.4. Use the two endpoint limits
and the multiplier convergence used in (12.3.25). -/
theorem sqpExercise12_3
    (problem : StandardPenaltyProblem n m)
    (x d : ℕ → Point)
    (B : ℕ → Point →L[ℝ] Point)
    (lam : ℕ → Multiplier)
    (h1231 : HasSqpSuperlinearConvergenceAssumptions problem x)
    (hTrial : Tendsto (fun k => x k + d k) atTop (nhds h1231.xStar))
    (hl : Tendsto lam atTop (nhds h1231.lamStar))
    (hBselfAdjoint : ∀ᶠ k in atTop, IsSelfAdjoint (B k))
    (hAssumption1232 :
      satisfiesEventualSqpSubproblemAssumption
        x
        h1231.xStar
        (fun k ↦
          ∇ problem.objective (x k) -
            problem.activeConstraintJacobian (x k) h1231.xStar h1231.lamStar)
        B
        problem.activeConstraintJacobian
        problem.activeConstraintValues
        d)
    (hStepRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖x k - h1231.xStar‖ ≠ 0)
    (hProjectedStationarityResidualRatioDenominator_ne :
      ∀ᶠ k in atTop, ‖d k‖ ≠ 0)
    (hLam :
      ∀ᶠ k in atTop,
        ∇ problem.objective (x k) + B k (d k) =
          problem.activeConstraintJacobian (x k) h1231.xStar (lam k)) :
    HasSuperlinearlyConvergentStep x d h1231.xStar ↔
      Tendsto
        (sqpProjectedStationarityResidualRatio problem h1231.xStar x d lam)
        atTop
        (nhds (0 : ℝ)) := by
  have hd : Tendsto d atTop (nhds 0) := by
    simpa using hTrial.sub h1231.tendsto_xSeq
  have hlActive (i : Fin m) (_ : i ∈ problem.activeConstraintSet h1231.xStar) :
      Tendsto (fun k => lam k i) atTop (nhds (h1231.lamStar i)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) i).continuousAt.tendsto.comp hl
  exact HasSuperlinearlyConvergentStep.iff_projectedStationarityResidualRatio_tendsto_zero
    problem x d B lam h1231 hd hlActive hBselfAdjoint hAssumption1232
    hStepRatioDenominator_ne hProjectedStationarityResidualRatioDenominator_ne hLam

end
