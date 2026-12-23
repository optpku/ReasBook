/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Algorithm_10_4_1
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_3_extra_1
import ReasLib.Optimization.Constraints.InteriorPoint.OrthantLinearQuadratic

open scoped BigOperators

-- Domain sampling:
-- * primary domain: Chapter 10 penalty-method owner surfaces for the Exercise
--   10.3/10.4 inequality-constrained problem on `ℝ²`: the augmented-Lagrangian
--   stage objective from Section 10.4 and the strict-feasible-set owner from
--   Section 10.3
-- * inspected project owner/view declarations:
--   `StandardPenaltyProblem` and `c⁽-⁾[problem]` in `Definition_10_1_extra_1`,
--   `StandardPenaltyProblem.augmentedLagrangian` and
--   `StandardPenaltyProblem.augmentedLagrangian_eq` in `Algorithm_10_4_1`,
--   `InteriorPointPenaltyProblem.toStandardPenaltyProblem` in
--   `Definition_10_3_extra_1`,
--   `InteriorPointPenaltyProblem.strictFeasibleSet` and
--   `InteriorPointPenaltyProblem.mem_strictFeasibleSet_iff` in
--   `Definition_10_3_extra_1`,
--   the inherited exercise data `OrthantLinearQuadratic.objective`,
--   `OrthantLinearQuadratic.constraint`, `OrthantLinearQuadratic.initialPoint`,
--   `OrthantLinearQuadratic.barrierMinimizer`,
--   `OrthantLinearQuadratic.mem_strictFeasibleSet_iff`, and
--   `OrthantLinearQuadratic.optimizer` in `OrthantLinearQuadratic`
-- * best owner abstractions: the canonical Chapter 10 owner for the constrained
--   problem surface is `OrthantLinearQuadratic.problem.toStandardPenaltyProblem`,
--   and the stage objective is its `augmentedLagrangian`; meanwhile
--   `OrthantLinearQuadratic.problem.strictFeasibleSet` is the canonical owner for
--   the strict-interiority statement about the barrier minimizer
-- * primitive data vs. derived API:
--   primitive data for this exercise are inherited from `OrthantLinearQuadratic.problem`;
--   the initial augmented objective and its explicit minimizer are derived from
--   that owner together with the inherited Exercise 10.3 point data; the
--   coordinate positivity inequalities are derived from strict-feasible-set
--   membership, not primitive data

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Exercise_10_4.lean
Chapter10 Exercise 10.4 (1): with the explicit candidate
`chapter10Exercise104InitialAugmentedMinimizer σ`, the initial
augmented-Lagrangian subproblem is minimized on `Set.univ`. -/
#check (_root_.OrthantLinearQuadratic.isMinOn_initialAugmentedMinimizer :
    ∀ (σ : EuclideanSpace ℝ (Fin 2)) (hσ : ∀ i : Fin 2, 0 < σ i),
    IsMinOn
      (OrthantLinearQuadratic.initialAugmentedObjective σ)
      Set.univ
      (OrthantLinearQuadratic.initialAugmentedMinimizer σ))

/- The initial augmented-Lagrangian stage objective for Exercise 10.4 is the
Chapter 10 owner
`OrthantLinearQuadratic.problem.toStandardPenaltyProblem.augmentedLagrangian`
specialized at the source initial multiplier `(1, 1)`, namely
`OrthantLinearQuadratic.initialPoint`, and penalty vector `σ`. -/
#check (_root_.OrthantLinearQuadratic.initialAugmentedObjective :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)

/- The initial augmented-Lagrangian subproblem separates by coordinates: the
`x 0` minimizer is `0`, and the `x 1` minimizer is `2 / (σ 1 + 2)` while
`σ 1 ≤ 2`, then `1 / 2` once the penalty parameter reaches the threshold where
the constrained optimum is already selected. -/
#check (_root_.OrthantLinearQuadratic.initialAugmentedMinimizer :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))

/- The explicit first augmented-Lagrangian stage minimizer for the Exercise
10.3 problem with initial multipliers `(1, 1)` is
`(0, if σ 1 ≤ 2 then 2 / (σ 1 + 2) else 1 / 2)`. -/
#check (_root_.OrthantLinearQuadratic.initialAugmentedMinimizer_eq :
    ∀ (σ : EuclideanSpace ℝ (Fin 2)),
    OrthantLinearQuadratic.initialAugmentedMinimizer σ =
      EuclideanSpace.single 1
        (if σ 1 ≤ 2 then 2 / (σ 1 + 2) else (1 / 2 : ℝ)))

/- Helper for Chapter10 Exercise 10.4: the initial augmented-Lagrangian objective splits into
the independent `x 0` and `x 1` scalar blocks used in the source proof. -/
#check (_root_.OrthantLinearQuadratic.initialAugmentedObjective_split :
    ∀ (σ x : EuclideanSpace ℝ (Fin 2)),
    OrthantLinearQuadratic.initialAugmentedObjective σ x =
      (if x 0 < 1 / σ 0 then
        (1 / 2 : ℝ) * σ 0 * (x 0) ^ (2 : ℕ)
      else
        x 0 - 1 / (2 * σ 0)) +
      (if x 1 < 1 / σ 1 then
        ((σ 1 + 2) / 2 : ℝ) * (x 1) ^ (2 : ℕ) - 2 * x 1
      else
        (x 1) ^ (2 : ℕ) - x 1 - 1 / (2 * σ 1)))

/- If the second penalty coordinate already satisfies `2 ≤ σ 1`, then the
first augmented-Lagrangian stage reaches the constrained optimizer
`(0, 1 / 2)ᵀ` from Exercise 10.3. -/
#check (_root_.OrthantLinearQuadratic.initialAugmentedMinimizer_eq_optimizer_of_two_le :
    ∀ (σ : EuclideanSpace ℝ (Fin 2)) (hσ₁ : 2 ≤ σ 1),
    OrthantLinearQuadratic.initialAugmentedMinimizer σ = OrthantLinearQuadratic.optimizer)

/- For every positive barrier parameter `τ`, the logarithmic barrier minimizer
from Exercise 10.3 lies in the canonical strict feasible set, so it remains
strictly interior instead of landing exactly on `(0, 1 / 2)ᵀ` at a finite
stage. -/
#check (@_root_.OrthantLinearQuadratic.barrierMinimizer_mem_strictFeasibleSet :
    ∀ (τ : ℝ) (hτ : 0 < τ),
    OrthantLinearQuadratic.barrierMinimizer τ ∈
      OrthantLinearQuadratic.problem.strictFeasibleSet)

/- The owner-level strict-feasibility statement for the Exercise 10.3 barrier
minimizer immediately yields the coordinatewise positivity inequalities. -/
#check (_root_.OrthantLinearQuadratic.barrierMinimizer_positive :
    ∀ (τ : ℝ) (hτ : 0 < τ),
    0 < OrthantLinearQuadratic.barrierMinimizer τ 0 ∧
      0 < OrthantLinearQuadratic.barrierMinimizer τ 1)

/- Unfolding `chapter10Exercise104InitialAugmentedObjective σ x` gives the
specialized Chapter 10 augmented Lagrangian for the Exercise 10.3 problem,
namely the concrete source objective plus the two inequality-block summands
with initial multipliers equal to `1`. -/
#check (_root_.OrthantLinearQuadratic.initialAugmentedObjective_eq :
    ∀ (σ : EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)),
    OrthantLinearQuadratic.initialAugmentedObjective σ x =
      OrthantLinearQuadratic.objective x +
        ∑ i : Fin 2,
          if OrthantLinearQuadratic.constraint i x <
              OrthantLinearQuadratic.initialPoint i / σ i then
            (-(OrthantLinearQuadratic.initialPoint i) * OrthantLinearQuadratic.constraint i x +
              (1 / 2 : ℝ) * σ i * (OrthantLinearQuadratic.constraint i x) ^ (2 : ℕ))
          else
            (-((1 / 2 : ℝ) * (OrthantLinearQuadratic.initialPoint i) ^ (2 : ℕ) / σ i)))
