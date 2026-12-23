/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_17
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_14
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_21
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Proposition_2_13
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_19

import ReasLib.Optimization.EstimatingSequence.StrongConvex

open AffineMap
open scoped Gradient

universe u

#check (_root_.strongConvexEstimatingFunction :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (μ : ℝ) → (f φ₀ : E → ℝ) → (y : ℕ → E) → (α : ℕ → ℝ) → ℕ → E → ℝ)

#check (_root_.strongConvexEstimatingFunction_zero :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : ℝ) (f φ₀ : E → ℝ) (y : ℕ → E) (α : ℕ → ℝ),
    strongConvexEstimatingFunction μ f φ₀ y α 0 = φ₀)

#check (_root_.strongConvexEstimatingFunction_succ :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : ℝ) (f φ₀ : E → ℝ) (y : ℕ → E) (α : ℕ → ℝ) (k : ℕ),
    strongConvexEstimatingFunction μ f φ₀ y α (k + 1) =
      lineMap
        (strongConvexEstimatingFunction μ f φ₀ y α k)
        (quadraticallyRegularizedObjective (firstOrderTaylorModelAt f (y k)) μ (y k))
        (α k))

#check (_root_.strongConvexEstimatingFunction_succ_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (μ : ℝ) (f φ₀ : E → ℝ) (y : ℕ → E) (α : ℕ → ℝ) (k : ℕ) (x : E),
    strongConvexEstimatingFunction μ f φ₀ y α (k + 1) x =
      (1 - α k) * strongConvexEstimatingFunction μ f φ₀ y α k x +
        α k * (f (y k) + inner ℝ (∇ f (y k)) (x - y k) +
          (μ / 2) * ‖x - y k‖ ^ (2 : ℕ)))

#check (_root_.strongConvexEstimatingFunction_upper_bound_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {f φ₀ : E → ℝ} {y : ℕ → E} {α : ℕ → ℝ},
    StrongConvexOn Set.univ μ f →
    (∀ k, HasGradientAt f (∇ f (y k)) (y k)) →
    (∀ k, α k ∈ Set.Icc (0 : ℝ) 1) → ∀ (k : ℕ) (x : E),
    strongConvexEstimatingFunction μ f φ₀ y α k x ≤
      (1 - estimatingWeight α k) * f x + estimatingWeight α k * φ₀ x)

#check (_root_.strongConvexEstimatingFunction_upper_bound :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {f φ₀ : E → ℝ} {y : ℕ → E} {α : ℕ → ℝ},
    StrongConvexOn Set.univ μ f →
    (∀ k, HasGradientAt f (∇ f (y k)) (y k)) →
    (∀ k, α k ∈ Set.Icc (0 : ℝ) 1) → ∀ (k : ℕ),
    strongConvexEstimatingFunction μ f φ₀ y α k ≤ lineMap f φ₀ (estimatingWeight α k))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Lemma_2_8.lean
The quadratic tangent updates give an estimating sequence when the canonical weights
tend to zero. Strict interpolation coefficients with divergent partial sums are one
sufficient condition for this limit in the textbook. The convex case takes `μ = 0`. -/
#check (_root_.strongConvexEstimatingFunction_isEstimatingSequence :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : ℝ} {f : E → ℝ},
    StrongConvexOn Set.univ μ f →
    ∀ (φ₀ : E → ℝ) (y : ℕ → E) (α : ℕ → ℝ),
    (∀ k, HasGradientAt f (∇ f (y k)) (y k)) →
    (∀ k, α k ∈ Set.Icc (0 : ℝ) 1) →
    Filter.Tendsto (Real.toNNReal ∘ estimatingWeight α) Filter.atTop (nhds 0) →
    IsEstimatingSequence f
      (strongConvexEstimatingFunction μ f φ₀ y α)
      (Real.toNNReal ∘ estimatingWeight α))
