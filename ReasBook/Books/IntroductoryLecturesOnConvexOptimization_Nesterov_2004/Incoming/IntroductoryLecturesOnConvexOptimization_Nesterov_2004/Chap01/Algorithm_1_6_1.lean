/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.ConvexAnalysisMonotoneOperators_BauschkeCombettes_2017.Chap02.Example_2_57
import ReasLib.Optimization.Algorithms.GradientDescent.Iteration

open scoped Gradient

noncomputable section

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Algorithm_1_6_1.lean
Algorithm 1.6.1 defines the gradient-method trajectory from an objective `f`, a step-size
schedule `hₖ`, and an initial point `x₀`. It starts at `x₀` and recursively sets
`xₖ₊₁ = xₖ - hₖ • ∇ f (xₖ)`. For a constant schedule, the same trajectory is obtained
by iterating a single update map. The source uses `ℝⁿ`. The recursion uses no coordinates
or finite-dimensional operations, so it is defined on real Hilbert spaces. -/
#check (_root_.gradient_method :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → (ℕ → ℝ) → E → ℕ → E)

#check (_root_.gradient_method_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (t : ℕ → ℝ) (x0 : E), _root_.gradient_method f t x0 0 = x0)

#check (_root_.gradient_method_succ :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (t : ℕ → ℝ) (x0 : E) (k : ℕ),
    _root_.gradient_method f t x0 (k + 1) =
      _root_.gradient_method f t x0 k - t k • ∇ f (_root_.gradient_method f t x0 k))

#check (_root_.gradient_method_const_eq_iterate :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (α : ℝ) (x0 : E) (k : ℕ),
    _root_.gradient_method f (fun _ ↦ α) x0 k = (fun x ↦ x - α • ∇ f x)^[k] x0)

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Algorithm 1.6.1: the gradient method associated to an initial point `x₀`, a step-size
schedule `hₖ`, and an objective `f` is the trajectory defined recursively by
`xₖ₊₁ = xₖ - hₖ • ∇ f (xₖ)`. -/
noncomputable abbrev gradientMethod (stepSize : ℕ → ℝ) (f : E → ℝ) (x0 : E) : ℕ → E :=
  _root_.gradient_method f stepSize x0

section

variable (stepSize : ℕ → ℝ) (f : E → ℝ) (x0 : E)

/-- The gradient method starts at the prescribed initial point. -/
@[simp] theorem gradientMethod_zero :
    gradientMethod stepSize f x0 0 = x0 :=
  _root_.gradient_method_zero f stepSize x0

/-- The iterates of `gradientMethod` satisfy the textbook update rule at each step. -/
@[simp] theorem gradientMethod_succ (k : ℕ) :
    gradientMethod stepSize f x0 (k + 1) =
      gradientMethod stepSize f x0 k -
        stepSize k • ∇ f (gradientMethod stepSize f x0 k) :=
  _root_.gradient_method_succ f stepSize x0 k

end

/-- For a constant stepsize, `gradientMethod` agrees with iterating the single gradient-step map. -/
theorem gradientMethod_const_eq_iterate
    (f : E → ℝ) (α : ℝ) (x0 : E) (k : ℕ) :
    gradientMethod (fun _ ↦ α) f x0 k =
      (fun x ↦ x - α • ∇ f x)^[k] x0 :=
  _root_.gradient_method_const_eq_iterate f α x0 k

end
