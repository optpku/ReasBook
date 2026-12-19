/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter11.Algorithm_11_3_1
import ReasLib.Optimization.EqualityConstrained.GeneralizedReducedGradient.Convergence

open Filter
open scoped Matrix.Norms.Frobenius

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap11/Theorem_11_3_2.lean
Chapter 11 Theorem 11.3.2 uses the sufficient-decrease test (11.3.5) in Step 7.
-/
#check (@_root_.GRGSufficientDecreaseMethod.tendsto_reducedGradientNorm_zero_or_objective_tendsto_atBot :
    ∀ {basicDim nonbasicDim : ℕ} (β : ℝ)
    (method : GRGSufficientDecreaseMethod (basicDim := basicDim) (nonbasicDim := nonbasicDim) β)
    (hC2f : ContDiff ℝ 2 method.objective)
    (hC2c : ContDiff ℝ 2 method.constraint)
    (hBoundedABInv :
      GeneralizedReducedGradientRun.uniformlyBoundedBasicJacobianInverse
        (GRGSufficientDecreaseMethod.toRun method))
    (hBoundedAlpha0Inv :
      ∃ C ∈ Set.Ici (0 : ℝ),
        ∀ k, 1 ≤ k → method.active (k + 1) → ‖(method.initialStepSize k)⁻¹‖ ≤ C)
    (hUniformAcceptanceThreshold : method.HasUniformAcceptanceThreshold)
    (hβ : β ∈ Set.Ioo (0 : ℝ) 1)
    (hε : method.ε = 0)
    (hNonterminating : ∀ k, 1 ≤ k → method.active k),
    Tendsto (fun k : ℕ ↦ ‖method.reducedGradient k‖) atTop (nhds (0 : ℝ)) ∨
      Tendsto (fun k : ℕ ↦ method.objective (method.iterate k)) atTop atBot)
