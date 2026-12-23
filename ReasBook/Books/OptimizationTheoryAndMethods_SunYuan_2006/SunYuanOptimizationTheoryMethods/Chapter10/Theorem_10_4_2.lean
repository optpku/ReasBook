/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_4_2.RunSemantics
import ReasLib.Optimization.Algorithms.AugmentedLagrangian.Convergence

/-!
# Sun–Yuan, Theorem 10.4.2

The proof on pp. 477–478 compares the returned subproblem values to those
at one fixed feasible point. An additive error bounded independently of
the stage preserves this argument. The error budget in the definition of
a single approximate minimizer alone is insufficient.
-/

noncomputable section

variable {n m : ℕ}

/-- The conclusion for the same run and the prescribed positive tolerance.
For exact global minimization take `η = 0`. -/
theorem augmentedLagrangianMethod_fixedTolerance_finiteTermination_or_liminfBot
    (problem : StandardPenaltyProblem n m)
    (hFeasible : Set.Nonempty problem.feasibleSet)
    (method : AugmentedLagrangianMethod n m) {ε η : ℝ}
    (hε : 0 < ε) (hRun : method.isRunOf problem ε)
    (hError : ∀ k, 1 ≤ k → ∀ y,
      method.stageObjective k (method.iterate (k + 1)) ≤ method.stageObjective k y + η) :
    method.finiteTerminationOrObjectiveLiminfBot problem ε := by
  refine ⟨hRun, method.finite_or_unbounded_of_uniform_subproblem_error
    (hRun.2.symm ▸ hε) ?_ hError⟩
  rw [hRun.1]
  exact hFeasible

/-- The existential formulation follows by retaining the original witness.
No increase of the stopping tolerance is needed. -/
theorem augmentedLagrangianMethod_existsTolerance_finiteTermination_or_liminfBot
    (problem : StandardPenaltyProblem n m)
    (hFeasible : Set.Nonempty problem.feasibleSet)
    (hRun : ∃ ε : ℝ, 0 < ε ∧ ∃ method : AugmentedLagrangianMethod n m,
      method.isRunOf problem ε ∧ ∃ η : ℝ, ∀ k, 1 ≤ k → ∀ y,
        method.stageObjective k (method.iterate (k + 1)) ≤ method.stageObjective k y + η) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ method : AugmentedLagrangianMethod n m,
      method.finiteTerminationOrObjectiveLiminfBot problem ε := by
  obtain ⟨ε, hε, A, hA, η, hη⟩ := hRun
  exact ⟨ε, hε, A, augmentedLagrangianMethod_fixedTolerance_finiteTermination_or_liminfBot
    problem hFeasible A hε hA hη⟩

/-- Unpacking a recorded Chapter10 Theorem 10.4.2 run-level conclusion yields the explicit source
dichotomy: the run either finitely terminates or its objective values satisfy the
`liminf = -∞` alternative. -/
theorem AugmentedLagrangianMethod.finiteTermination_or_objectiveFrequentlyBelowEveryReal
    (method : AugmentedLagrangianMethod n m)
    {problem : StandardPenaltyProblem n m} {ε : ℝ}
    (hAlternative : method.finiteTerminationOrObjectiveLiminfBot problem ε) :
    method.finitelyTerminates ∨ method.objectiveFrequentlyBelowEveryReal := by
  -- Unpack the bundled theorem predicate and keep only the advertised dichotomy.
  rcases
      (AugmentedLagrangianMethod.finiteTerminationOrObjectiveLiminfBot_iff
        method problem ε).1 hAlternative with
    ⟨_, hConclusion⟩
  exact hConclusion
