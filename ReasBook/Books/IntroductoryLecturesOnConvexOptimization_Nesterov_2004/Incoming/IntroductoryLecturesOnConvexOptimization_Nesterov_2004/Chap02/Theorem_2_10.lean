/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.GradientMonotonicity
import ReasLib.Analysis.Convex.StrongConvex

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_10.lean
The Euclidean C¹ theorem specializes the equivalence between strong convexity,
the strong gradient-monotonicity inequality, and the quadratic Jensen inequality.
-/
#check (_root_.strongConvexOn_tfae :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {μ : ℝ} {Q : Set E} {f : E → ℝ}
    (hQ : Convex ℝ Q) (hf_diff : DifferentiableOn ℝ f Q),
    List.TFAE
      [ StrongConvexOn Q μ f
      , ∀ ⦃x y : E⦄ (_ : x ∈ Q) (_ : y ∈ Q),
          μ * ‖x - y‖ ^ (2 : ℕ) ≤ inner ℝ (gradientWithin f Q x - gradientWithin f Q y) (x - y)
      , ∀ ⦃x y : E⦄ (_ : x ∈ Q) (_ : y ∈ Q) ⦃α : ℝ⦄ (_ : α ∈ Set.Icc (0 : ℝ) 1),
          f (α • x + (1 - α) • y) + α * (1 - α) * (μ / 2) * ‖x - y‖ ^ (2 : ℕ) ≤
            α * f x + (1 - α) * f y ])

#check (_root_.strongConvexOn_iff_gradient_monotone :
    ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {μ : ℝ} {Q : Set E} {f : E → ℝ}
    (hQ : Convex ℝ Q) (hf_diff : DifferentiableOn ℝ f Q),
    StrongConvexOn Q μ f ↔
      ∀ ⦃x y : E⦄ (_ : x ∈ Q) (_ : y ∈ Q),
        μ * ‖x - y‖ ^ (2 : ℕ) ≤
          inner ℝ (gradientWithin f Q x - gradientWithin f Q y) (x - y))

#check (_root_.strongConvexOn_iff_quadratic_jensen_bound :
    ∀ {X : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
      {μ : ℝ} {Q : Set X} {f : X → ℝ}
    (hQ : Convex ℝ Q),
    StrongConvexOn Q μ f ↔
      ∀ ⦃x y : X⦄ (_ : x ∈ Q) (_ : y ∈ Q) ⦃α : ℝ⦄ (_ : α ∈ Set.Icc (0 : ℝ) 1),
        f (α • x + (1 - α) • y) + α * (1 - α) * (μ / 2) * ‖x - y‖ ^ (2 : ℕ) ≤
          α * f x + (1 - α) * f y)
