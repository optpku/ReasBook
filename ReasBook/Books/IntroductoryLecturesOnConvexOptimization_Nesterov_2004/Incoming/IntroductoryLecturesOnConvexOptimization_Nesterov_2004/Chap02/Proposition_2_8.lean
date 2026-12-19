/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Algorithm_2_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Lemma_1_6_6
import ReasLib.Optimization.Algorithms.GradientDescent.SufficientDecrease

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_8.lean
For a C¹ objective with globally L-Lipschitz gradient on a real Hilbert space, the
objective values along constant-step gradient descent are antitone for 0 ≤ α ≤ 2 / L.
The pointwise quadratic descent bound specializes to the gradient-method trajectory.
Its decrease term is nonnegative on this step-size range, so successive objective
values do not increase. The successor inequality also follows from antitonicity
by `Nat.le_succ`. The textbook range 0 < α ≤ 2 / L is included, and its ℝⁿ formulation
is recovered by taking `E := EuclideanSpace ℝ (Fin n)`.
-/
#check (_root_.GradientDescent.value_antitone_of_const_step :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) {L : NNReal} {α : ℝ} (x0 : E),
    ContDiff ℝ 1 f → LipschitzWith L (∇ f) → 0 ≤ α → α ≤ 2 / (L : ℝ) →
      Antitone (fun k ↦ f (_root_.gradient_method f (fun _ ↦ α) x0 k)))

#check (_root_.GradientDescent.value_nonincreasing_step_of_const_step :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) {L : NNReal} {α : ℝ} (x0 : E),
    ContDiff ℝ 1 f → LipschitzWith L (∇ f) → 0 ≤ α → α ≤ 2 / (L : ℝ) →
      ∀ k : ℕ, f (_root_.gradient_method f (fun _ ↦ α) x0 (k + 1)) ≤
        f (_root_.gradient_method f (fun _ ↦ α) x0 k))
