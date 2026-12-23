/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_6_1
import ReasLib.Optimization.Algorithms.GradientDescent.Iteration

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Algorithm_2_1.lean
Algorithm 2.1 reuses the recursive first-order optimization trajectory of Chapter 1.
Given an objective `f`, a step-size schedule `t`, and an initial point `x₀` in a
complete real inner-product space, `gradient_method f t x₀` starts at `x₀` and sets
`xₖ₊₁ = xₖ - t k • ∇ f (xₖ)`. With constant step size `α`, the trajectory is
obtained by iterating the single update map `x ↦ x - α • ∇ f x`.
-/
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
