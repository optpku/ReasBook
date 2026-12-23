/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.Calculus.Gradient.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_3
import ReasLib.Optimization.Algorithms.Descent.Run

-- Definition 1.4.3 gives the descent-direction predicate and its consequences
-- `IsDescentDirectionAt.inner_gradient_neg` and `IsDescentDirectionAt.differentiableAt`.
-- The gradient at a differentiable iterate is supplied by `DifferentiableAt.hasGradientAt`.

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Algorithm_1_5_1.lean
The source describes a basic descent method on `ℝ^n`. The same data and laws use only
the complete real inner-product space underlying the descent-direction predicate.
-/
#check (_root_.Descent.Run :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → Type u)

#check (_root_.Descent.Run.iterates :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ}, Descent.Run f → ℕ → E)

#check (_root_.Descent.Run.iterates_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (A : Descent.Run f) (k : ℕ), A.iterates k = A.x k)

#check (_root_.Descent.Run.hasGradientAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (A : Descent.Run f) (k : ℕ),
    HasGradientAt f (gradient f (A.x k)) (A.x k))

#check (_root_.Descent.Run.terminatedAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ}, Descent.Run f → ℕ → Prop)

#check (_root_.Descent.Run.terminatedAt_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (A : Descent.Run f) (k : ℕ),
    A.terminatedAt k ↔ ‖gradient f (A.x k)‖ ≤ A.ε)

#check (_root_.Descent.Run.step :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (A : Descent.Run f) {k : ℕ},
    A.ε < ‖gradient f (A.x k)‖ →
      IsDescentDirectionAt f (A.x k) (A.d k) ∧
        0 < A.α k ∧
        f (A.x k + A.α k • A.d k) < f (A.x k) ∧
        A.x (k + 1) = A.x k + A.α k • A.d k)

#check (_root_.Descent.Run.step_inner_gradient_neg :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} (A : Descent.Run f) {k : ℕ},
    A.ε < ‖gradient f (A.x k)‖ → inner ℝ (gradient f (A.x k)) (A.d k) < 0)
