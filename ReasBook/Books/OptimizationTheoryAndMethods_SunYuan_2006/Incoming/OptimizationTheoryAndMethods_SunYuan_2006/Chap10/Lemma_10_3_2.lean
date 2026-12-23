/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_3_extra_1
import ReasLib.Optimization.Constraints.InteriorPoint

universe u v

-- Semantic recall: `IsMinOn` is the canonical minimizer API, while
-- `Definition_10_3_extra_1` presents the barrier sum and strict-feasible-region surfaces.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap10/Lemma_10_3_2.lean
Chapter10 Lemma 10.3.2: if `δ = problem.barrierSum xσ` for a solution `xσ` of the
interior-point penalty subproblem with parameter `σ > 0`, and if the budget condition
`problem.barrierSum x ≤ δ` forces strict feasibility, then `xσ` also solves
`min problem.objective x` subject to `problem.barrierSum x ≤ δ`. -/
#check (_root_.InteriorPointPenaltyProblem.objective_isMinOn_barrierSublevel :
  ∀ {Point : Type u} {ι : Type v} [Fintype ι]
    (problem : InteriorPointPenaltyProblem Point ι)
    {σ : ℝ} (hσ : 0 < σ) (xσ : Point)
    (hxσ : IsMinOn (problem.penaltyFunction σ) problem.strictFeasibleSet xσ)
    (h_budget_strict :
      ∀ ⦃x : Point⦄,
        problem.barrierSum x ≤ problem.barrierSum xσ → x ∈ problem.strictFeasibleSet),
    IsMinOn
      problem.objective
      {x | problem.barrierSum x ≤ problem.barrierSum xσ}
      xσ)
