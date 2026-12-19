/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Filter.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_5_extra_1
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_4
import ReasLib.Analysis.Convergence.TrialStep

noncomputable section

open Filter Asymptotics

universe u

section

variable {E : Type u} [NormedAddCommGroup E]

-- Domain sampling:
-- * primary domain: asymptotic convergence rates for normed-space sequences.
-- * sampled core owners: mathlib's `Asymptotics.IsLittleO` / `=o[atTop]`,
--   Chapter 03's `HasSuperlinearConvergenceTo`, and Chapter 01's
--   `HasQSuperlinearConvergenceTo`.
-- * source/core/bridge triage: `HasSuperlinearlyConvergentStep` is the source-facing owner for
--   the SQP trial-step notion `(12.3.2)`. The raw ratio `sqpStepErrorRatio` is derived API, and
--   the little-`o` and Chapter 03 superlinear-sequence formulations are only bridges because the
--   source ratio uses totalized division, so equivalence with `=o[atTop]` needs an explicit
--   zero-denominator compatibility hypothesis.

/-- The SQP step error ratio `‖x k + d k - xStar‖ / ‖x k - xStar‖` from `(12.3.2)`. -/
def sqpStepErrorRatio (x d : ℕ → E) (xStar : E) : ℕ → ℝ :=
  fun k ↦ ‖x k + d k - xStar‖ / ‖x k - xStar‖

/-- The defining formula for `sqpStepErrorRatio`. -/
@[simp] theorem sqpStepErrorRatio_apply (x d : ℕ → E) (xStar : E) (k : ℕ) :
    sqpStepErrorRatio x d xStar k = ‖x k + d k - xStar‖ / ‖x k - xStar‖ := rfl

#check @_root_.HasSuperlinearlyConvergentStep

#check @_root_.hasSuperlinearlyConvergentStep_iff

#check @_root_.hasSuperlinearlyConvergentStep_iff_isLittleO

#check @_root_.HasSuperlinearlyConvergentStep.toHasSuperlinearConvergenceTo

#check @_root_.HasSuperlinearlyConvergentStep.toHasQSuperlinearConvergenceTo

#check @_root_.hasSuperlinearlyConvergentStep_iff_hasSuperlinearConvergenceTo

end
