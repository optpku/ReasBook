/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
public import ReasLib.Optimization.LineSearch.QuadraticInterpolation

/- Chapter 2, equation (2.4.25). -/
#check (@quadraticInterpolationStep : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℝ)

/- Chapter 2, Algorithm 2.4.2. The three-point recurrence used in Theorem 2.4.3. -/
#check (@quadraticInterpolationSequence : (ℝ → ℝ) → ℝ → ℝ → ℝ → ℕ → ℝ)
#check (@quadraticInterpolationSequence_step_eq :
  ∀ (φ : ℝ → ℝ) (a₀ a₁ a₂ : ℝ) (n : ℕ),
    quadraticInterpolationSequence φ a₀ a₁ a₂ (n + 3) =
      quadraticInterpolationStep φ
        (quadraticInterpolationSequence φ a₀ a₁ a₂ n)
        (quadraticInterpolationSequence φ a₀ a₁ a₂ (n + 1))
        (quadraticInterpolationSequence φ a₀ a₁ a₂ (n + 2)))

/- Chapter 2, Algorithm 2.4.2. A single line-search iteration on a three-point bracket. -/
#check (@QuadraticInterpolationThreePointBracket.step :
  ∀ {φ : ℝ → ℝ}, QuadraticInterpolationThreePointBracket φ →
    ∀ ε : ℝ, 0 < ε → QuadraticInterpolationThreePointStepResult φ)
