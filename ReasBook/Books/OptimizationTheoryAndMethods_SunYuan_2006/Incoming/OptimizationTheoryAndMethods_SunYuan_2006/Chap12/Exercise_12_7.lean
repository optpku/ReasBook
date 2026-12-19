/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Exercise_12_7
import Mathlib.Tactic.Recall

open Filter
section
local notation "Point" => LagrangeNewtonPoint 2
local notation "Multiplier" => LagrangeNewtonMultiplier 1
local notation "Reduced" => LagrangeNewtonPoint 1
local notation "IsReducedNullMap" => Exercise127IsReducedNullMap
local notation "IsReducedHessianStep" => Exercise127IsReducedHessianStep

-- S-086-L136
recall _root_.exercise127ConstraintJacobian_eq_constraintGradientMatrix (x : Point) :
    exercise127ConstraintJacobian x =
      (Matrix.toEuclideanLin
        (exercise127Problem.constraintGradientMatrix x)).toContinuousLinearMap

-- S-086-L205
recall _root_.exercise127_twoSidedReducedHessianIterates_convergeOneFastOneSlow :
    ∃ δ > 0,
      ∀ ε : ℝ, 0 < ε → ε < δ →
        ∃ d : ℕ → Point,
          ∃ B : ℕ → Reduced →L[ℝ] Reduced,
            ∃ Z : ℕ → Reduced →L[ℝ] Point,
              (∀ k : ℕ,
                exercise127DenominatorSafe (exercise127Iterates ε d k) ∧
                  IsReducedHessianStep
                    (gradient exercise127Problem.objective (exercise127Iterates ε d k))
                    (exercise127ConstraintJacobian (exercise127Iterates ε d k))
                    (exercise127Problem.constraintVector (exercise127Iterates ε d k))
                    (B k)
                    (Z k)
                    (d k)) ∧
                HasOneFastOneSlowConvergenceTo
                  (exercise127Iterates ε d)
                  exercise127Solution

end
