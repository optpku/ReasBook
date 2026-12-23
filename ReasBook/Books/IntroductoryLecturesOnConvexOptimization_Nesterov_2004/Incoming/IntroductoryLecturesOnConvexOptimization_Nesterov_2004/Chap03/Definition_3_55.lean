/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.BestValue

noncomputable section

/-
For a real sample sequence and a cutoff `k`, `bestFunctionValueUpTo` presents the inclusive
prefix minimum as an indexed infimum. The equality `best_achieved_function_value_eq_iInf`
identifies it with the finite minimum for objective `values` and iterate sequence `id`.
The pointwise bound, monotonicity under prefix extension, and attainment specialize the
corresponding finite-minimum laws. The same indexed infimum describes the sampled radius via
`bestRadiusUpTo` and the level-method history's `optimalValue` via
`levelMethodHistoryFromApproximateValues_optimalValue_eq` in `Proposition_3_50`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_55.lean:
Definition 3.55 gives the best sampled objective value over the inclusive prefix. -/
/-- Definition 3.55: the best sampled objective value up to step `k`, namely the infimum of the
sampled values indexed by `0, ..., k`. -/
abbrev bestFunctionValueUpTo (values : ℕ → ℝ) (k : ℕ) : ℝ :=
  ⨅ j : Fin (k + 1), values j

/-- The best sampled radius up to step `k`, namely the infimum of the sampled radii indexed by
`0, ..., k`. -/
abbrev bestRadiusUpTo (radii : ℕ → ℝ) (k : ℕ) : ℝ :=
  bestFunctionValueUpTo radii k

/-- The best sampled objective value up to step `k` is bounded above by each sampled value among
the first `k + 1` terms. -/
theorem bestFunctionValueUpTo_le
    {values : ℕ → ℝ} {k : ℕ} (j : Fin (k + 1)) :
    bestFunctionValueUpTo values k ≤ values j := by
  simpa only [bestFunctionValueUpTo, best_achieved_function_value_eq_iInf, id] using
    (best_achieved_function_value_le_objective_value values id k j
      (Finset.mem_range.mpr j.isLt))

/-- Adding one more sample point cannot increase the best sampled objective value. -/
theorem bestFunctionValueUpTo_antitone_step
    {values : ℕ → ℝ} (k : ℕ) :
    bestFunctionValueUpTo values (k + 1) ≤ bestFunctionValueUpTo values k := by
  simpa only [bestFunctionValueUpTo, best_achieved_function_value_eq_iInf, id] using
    (best_achieved_function_value_antitone_step values id k)

/-- The best sampled objective value up to step `k` is attained by one of the first `k + 1`
samples. -/
theorem bestFunctionValueUpTo_exists_eq
    (values : ℕ → ℝ) (k : ℕ) :
    ∃ j : Fin (k + 1), values j = bestFunctionValueUpTo values k := by
  simpa only [bestFunctionValueUpTo, best_achieved_function_value_eq_iInf, id] using
    (best_achieved_function_value_exists_eq values id k)
