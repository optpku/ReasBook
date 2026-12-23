/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.EllipsoidComplexity

/-
Theorem 5.4.9.1 derives a uniform total arithmetic-work bound for the ellipsoid method
from the iteration-count, oracle-cost, and additional per-iteration overhead bounds of
Definition 5.4.9.2. Adding the two per-iteration rates gives `O(n (m + n))`. Multiplying
by the iteration-count rate gives `O(n^3 (m + n) log (1 / ε))` with one constant for all
accuracies `ε ∈ (0, 1)` and positive dimensions `m` and `n`.

The complexity predicates act directly on the primitive cost and iteration functions,
as in the chapter's short-step barrier bound and the analytical complexity predicate for
general iterative schemes. The unfolding equivalence gives the explicit positive constant
form of the total estimate.
-/

#check (_root_.EllipsoidMethod.HasTotalArithmeticComplexityBound :
  (ℝ → ℕ → ℕ) → (ℕ → ℕ → ℕ) → (ℕ → ℕ) → Prop)

#check (_root_.EllipsoidMethod.hasTotalArithmeticComplexityBound_iff :
  ∀ (iterationCount : ℝ → ℕ → ℕ)
    (oracleCostPerIteration : ℕ → ℕ → ℕ)
    (extraCostPerIteration : ℕ → ℕ),
    _root_.EllipsoidMethod.HasTotalArithmeticComplexityBound
        iterationCount oracleCostPerIteration extraCostPerIteration ↔
      ∃ C : ℝ,
        0 < C ∧
          ∀ {ε : ℝ} {m n : ℕ},
            ε ∈ Set.Ioo (0 : ℝ) 1 →
            0 < m →
            0 < n →
            (iterationCount ε n * (oracleCostPerIteration m n + extraCostPerIteration n) : ℝ) ≤
              C * (n : ℝ) ^ 3 * ((m : ℝ) + (n : ℝ)) * Real.log (1 / ε))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_9_1.lean
Theorem 5.4.9.1, the ellipsoid method's total arithmetic complexity. -/
#check (_root_.EllipsoidMethod.totalArithmeticComplexity_bound :
  ∀ (iterationCount : ℝ → ℕ → ℕ)
    (oracleCostPerIteration : ℕ → ℕ → ℕ)
    (extraCostPerIteration : ℕ → ℕ),
    _root_.EllipsoidMethod.HasComplexityBounds
      iterationCount oracleCostPerIteration extraCostPerIteration →
    _root_.EllipsoidMethod.HasTotalArithmeticComplexityBound
      iterationCount oracleCostPerIteration extraCostPerIteration)
