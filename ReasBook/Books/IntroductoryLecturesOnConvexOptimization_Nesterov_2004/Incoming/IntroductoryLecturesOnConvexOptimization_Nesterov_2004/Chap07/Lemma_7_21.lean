/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Algebra.Order.WeightedPotential

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Lemma_7_21.lean
In the quasi-Newton method, the nonlinear lower-support inequality gives the one-step
upper recursion for the estimating functions on the feasible set `Q`. This yields
the global estimating property for the transformed objective with the unnormalized
accumulated weights `A`.
-/
#check (_root_.estimating_function_le_mul_add_initial :
  ∀ {X : Type u} {α : Type v} [Semiring α] [PartialOrder α] [IsOrderedRing α]
    {Q : Set X} {hatF : X → α} {ψ : ℕ → X → α} {A a : ℕ → α},
    A 0 = 0 →
    (∀ k : ℕ, A (k + 1) = A k + a k) →
    (∀ k : ℕ, ∀ ⦃x : X⦄, x ∈ Q → ψ (k + 1) x ≤ ψ k x + a k * hatF x) →
    ∀ (k : ℕ) (x : X), x ∈ Q → ψ k x ≤ A k * hatF x + ψ 0 x)
