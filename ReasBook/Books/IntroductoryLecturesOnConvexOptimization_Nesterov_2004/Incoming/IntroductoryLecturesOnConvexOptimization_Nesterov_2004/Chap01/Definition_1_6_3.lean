/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_6_1
import ReasLib.Optimization.Algorithms.GradientDescent.LineSearch

universe u

open scoped Gradient

/-
The generic schedule condition uses a prescribed trajectory and direction field.
Here it is specialized to the gradient-method trajectory and its gradient vectors,
with differentiability at each iterate certifying the gradient that determines the search ray.
The generic condition also applies to the nonlinear conjugate-gradient directions in
Algorithm 1.9.9.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_6_3.lean
Definition 1.6.3. Each selected step minimizes the objective on the closed antigradient ray
at the corresponding iterate, where the objective is differentiable.
-/
#check (_root_.GradientDescent.IsExactLineSearch :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → (ℕ → ℝ) → E → Prop)

#check (_root_.SatisfiesExactLineSearchAlong :
  ∀ {X : Type u} [AddCommGroup X] [Module ℝ X],
    (X → ℝ) → (ℕ → X) → (ℕ → X) → (ℕ → ℝ) → Prop)

#check (_root_.SatisfiesExactLineSearchAlong.nonneg :
  ∀ {X : Type u} [AddCommGroup X] [Module ℝ X]
    {f : X → ℝ} {x p : ℕ → X} {stepSize : ℕ → ℝ},
    SatisfiesExactLineSearchAlong f x p stepSize →
      ∀ k : ℕ, stepSize k ∈ Set.Ici (0 : ℝ))

#check (_root_.SatisfiesExactLineSearchAlong.isMinOn :
  ∀ {X : Type u} [AddCommGroup X] [Module ℝ X]
    {f : X → ℝ} {x p : ℕ → X} {stepSize : ℕ → ℝ},
    SatisfiesExactLineSearchAlong f x p stepSize →
      ∀ k : ℕ,
        IsMinOn (fun h : ℝ ↦ f (x k - h • p k)) (Set.Ici (0 : ℝ)) (stepSize k))

#check (_root_.GradientDescent.IsExactLineSearch.differentiableAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {stepSize : ℕ → ℝ} {x0 : E},
    GradientDescent.IsExactLineSearch f stepSize x0 →
      ∀ k : ℕ, DifferentiableAt ℝ f (gradientMethod stepSize f x0 k))

#check (_root_.GradientDescent.IsExactLineSearch.hasGradientAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {stepSize : ℕ → ℝ} {x0 : E},
    GradientDescent.IsExactLineSearch f stepSize x0 →
      ∀ k : ℕ, HasGradientAt f (∇ f (gradientMethod stepSize f x0 k))
        (gradientMethod stepSize f x0 k))

#check (_root_.GradientDescent.IsExactLineSearch.along :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {stepSize : ℕ → ℝ} {x0 : E},
    GradientDescent.IsExactLineSearch f stepSize x0 →
      SatisfiesExactLineSearchAlong f (gradientMethod stepSize f x0)
        (fun k ↦ ∇ f (gradientMethod stepSize f x0 k)) stepSize)

#check (_root_.GradientDescent.IsExactLineSearch.nonneg :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {stepSize : ℕ → ℝ} {x0 : E},
    GradientDescent.IsExactLineSearch f stepSize x0 →
      ∀ k : ℕ, stepSize k ∈ Set.Ici (0 : ℝ))

#check (_root_.GradientDescent.IsExactLineSearch.isMinOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {stepSize : ℕ → ℝ} {x0 : E},
    GradientDescent.IsExactLineSearch f stepSize x0 →
      ∀ k : ℕ,
        IsMinOn
          (fun h : ℝ ↦
            f (gradientMethod stepSize f x0 k - h • ∇ f (gradientMethod stepSize f x0 k)))
          (Set.Ici (0 : ℝ)) (stepSize k))
