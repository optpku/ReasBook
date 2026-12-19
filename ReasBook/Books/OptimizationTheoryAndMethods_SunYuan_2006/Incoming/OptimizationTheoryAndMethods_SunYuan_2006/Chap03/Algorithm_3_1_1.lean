/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.Gradient.Basic
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_1_extra_1
import ReasLib.Optimization.Algorithms.GradientDescent.ExactRun

universe u

section

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Chapter 2 presents `IsExactLineSearchStepOnNonnegativeRay`, which is built on
-- mathlib's `IsMinOn`. Chapter 3 presents the direction and update as
-- `steepestDescentDirection` and `steepestDescentStep`.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Algorithm_3_1_1.lean
Chapter03 Algorithm 3.1.1 starts from `x₀` in a real Hilbert space and records
gradients `g k` and search directions `d k`. The stopping test is `‖g k‖ ≤ ε`.
When `ε < ‖g k‖`, it updates by exact line search in the negative-gradient direction.
-/
#check (_root_.GradientDescent.IsExactRun :
  (E → ℝ) → ℝ → E → (ℕ → E) → (ℕ → E) → (ℕ → E) → (ℕ → ℝ) → Prop)

variable {f : E → ℝ} {ε : ℝ} {x₀ : E} {x g d : ℕ → E} {α : ℕ → ℝ}

#check (_root_.GradientDescent.IsExactRun.mk :
  (0 < ε) → (x 0 = x₀) → (∀ k : ℕ, HasGradientAt f (g k) (x k)) →
    (∀ k, ε < ‖g k‖ → d k = -g k) →
    (∀ k, ε < ‖g k‖ → IsExactLineSearchStepOnNonnegativeRay f (x k) (d k) (α k)) →
    (∀ k, ε < ‖g k‖ → x (k + 1) = x k + α k • d k) →
    GradientDescent.IsExactRun f ε x₀ x g d α)

#check (_root_.GradientDescent.IsExactRun.gradient_eq :
  GradientDescent.IsExactRun f ε x₀ x g d α → ∀ k : ℕ, gradient f (x k) = g k)

#check (_root_.GradientDescent.IsExactRun.direction_eq_canonical :
  GradientDescent.IsExactRun f ε x₀ x g d α → ∀ {k : ℕ},
    ε < ‖g k‖ → d k = steepestDescentDirection f (x k))

#check (_root_.GradientDescent.IsExactRun.exactLineSearch_direction :
  GradientDescent.IsExactRun f ε x₀ x g d α → ∀ {k : ℕ}, ε < ‖g k‖ →
    IsExactLineSearchStepOnNonnegativeRay f (x k) (steepestDescentDirection f (x k)) (α k))

#check (_root_.GradientDescent.IsExactRun.next_eq_update :
  GradientDescent.IsExactRun f ε x₀ x g d α → ∀ {k : ℕ},
    ε < ‖g k‖ → x (k + 1) = steepestDescentStep f (x k) (α k))

#check (_root_.GradientDescent.IsExactRun.step :
  GradientDescent.IsExactRun f ε x₀ x g d α → ∀ {k : ℕ}, ε < ‖g k‖ →
    d k = steepestDescentDirection f (x k) ∧
      IsExactLineSearchStepOnNonnegativeRay f (x k) (steepestDescentDirection f (x k)) (α k) ∧
      x (k + 1) = steepestDescentStep f (x k) (α k))

/- The run predicate is proof-irrelevant. -/
#check (inferInstance : Subsingleton (GradientDescent.IsExactRun f ε x₀ x g d α))

end
