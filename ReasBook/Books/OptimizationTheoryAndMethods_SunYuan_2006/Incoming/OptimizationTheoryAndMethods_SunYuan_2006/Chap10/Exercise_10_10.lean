/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import ReasLib.Optimization.Constraints.ExactPenalty

noncomputable section

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Exercise_10_10.lean
Chapter10 Exercise 10.10: the objective and kernel comparisons of Lemma 10.6.2
are stated in the shared nonsmooth exact-penalty API. -/
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.objective_le_of_nonsmoothExactPenalty_isMinOn :
  ∀ {n m : ℕ} (problem : _root_.ReasLib.Optimization.Constraints.MixedConstraintProblem n m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)),
    (∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.nonsmoothExactPenalty h σ) Set.univ (x σ)) →
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
      problem.objective (x σ₁) ≤ problem.objective (x σ₂))

#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.kernel_le_of_nonsmoothExactPenalty_isMinOn :
  ∀ {n m : ℕ} (problem : _root_.ReasLib.Optimization.Constraints.MixedConstraintProblem n m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)),
    (∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.nonsmoothExactPenalty h σ) Set.univ (x σ)) →
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
      h (problem.constraintViolation (x σ₂)) ≤ h (problem.constraintViolation (x σ₁)))
