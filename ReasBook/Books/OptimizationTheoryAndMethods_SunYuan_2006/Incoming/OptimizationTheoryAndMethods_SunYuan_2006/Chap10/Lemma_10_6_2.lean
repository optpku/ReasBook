/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_6_extra_1
import ReasLib.Optimization.Constraints.ExactPenalty

-- `StandardPenaltyProblem` presents mixed equality/inequality constrained problems.
-- Its nonsmooth exact penalty has the form `x ↦ f(x) + σ * h(c⁽-⁾(x))`.
-- Section 10.2 uses `P_σ` for penalty-stage objectives with fixed problem data.
-- `PenaltyFunction.nonsmoothExact` is the bundled view for a strong distance kernel
-- and positive `σ`. Here `IsMinOn` expresses minimization of the unbundled objective.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Lemma_10_6_2.lean
Chapter10 Lemma 10.6.2 (1): if `0 < σ₁ < σ₂` and `x σ` globally minimizes the nonsmooth
exact-penalty objective `problem.nonsmoothExactPenalty h σ` for every positive `σ`, then
`f (x σ₂) ≥ f (x σ₁)`.
-/
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.objective_le_of_nonsmoothExactPenalty_isMinOn :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)),
    (∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.nonsmoothExactPenalty h σ) Set.univ (x σ)) →
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
      problem.objective (x σ₂) ≥ problem.objective (x σ₁))

/- Chapter10 Lemma 10.6.2 (2): under the same nonsmooth exact-penalty minimizer hypotheses,
the kernel of the signed constraint violation satisfies
`h (c⁽-⁾[problem] (x σ₂)) ≤ h (c⁽-⁾[problem] (x σ₁))` whenever `0 < σ₁ < σ₂`. -/
#check (@_root_.ReasLib.Optimization.Constraints.MixedConstraintProblem.kernel_le_of_nonsmoothExactPenalty_isMinOn :
  ∀ {n m : ℕ} (problem : StandardPenaltyProblem n m)
    (h : EuclideanSpace ℝ (Fin m) → ℝ) (x : ℝ → EuclideanSpace ℝ (Fin n)),
    (∀ {σ : ℝ}, 0 < σ → IsMinOn (problem.nonsmoothExactPenalty h σ) Set.univ (x σ)) →
    ∀ {σ₁ σ₂ : ℝ}, 0 < σ₁ → σ₁ < σ₂ →
      h (c⁽-⁾[problem] (x σ₂)) ≤ h (c⁽-⁾[problem] (x σ₁)))
