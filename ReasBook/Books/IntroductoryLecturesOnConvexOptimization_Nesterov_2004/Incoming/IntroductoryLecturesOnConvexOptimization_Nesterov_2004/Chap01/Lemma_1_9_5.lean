/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Optimality.AffineSearch

open scoped Gradient

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Lemma_1_9_5.lean
Lemma 1.9.5. Suppose the objective is differentiable at each iterate and each positive
iterate lies in and minimizes it on the affine space through the initial iterate directed
by the span of all earlier gradients. Then the gradients at distinct iterates are orthogonal.
-/
#check (_root_.gradients_pairwise_orthogonal_of_isMinOn_affineSpan_gradients :
  ∀ (f : E → ℝ) (x : ℕ → E)
    (_hdiff : ∀ k : ℕ, DifferentiableAt ℝ f (x k))
    (_hmin : ∀ k : ℕ, 0 < k →
      let searchSpace : AffineSubspace ℝ E :=
        AffineSubspace.mk' (x 0)
          (Submodule.span ℝ (Set.range fun j : Fin k ↦ ∇ f (x j)))
      x k ∈ searchSpace ∧ IsMinOn f (searchSpace : Set E) (x k))
    {k i : ℕ} (_hki : k ≠ i),
    inner ℝ (∇ f (x k)) (∇ f (x i)) = 0)
