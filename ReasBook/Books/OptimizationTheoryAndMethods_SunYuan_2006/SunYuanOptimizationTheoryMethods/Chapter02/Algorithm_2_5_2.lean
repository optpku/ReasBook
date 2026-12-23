/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_1_extra_1
import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_4
import Mathlib.Analysis.InnerProductSpace.Basic
import ReasLib.Optimization.LineSearch.ArmijoBacktracking
import ReasLib.Optimization.LineSearch.Backtracking

#check @_root_.backtrackingArmijoStepSizes

#check @_root_.backtrackingArmijoStepSizes_pos

#check @_root_.backtrackingArmijoStepSizes_strictReduction

#check @_root_.isBacktrackingStepSequence_backtrackingArmijoStepSizes

section Armijo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- Source/core/bridge triage:
-- * source-facing: a successful Armijo backtracking step with shrink factors in `[l, u]`,
--   recorded by its finite accepted/rejected trial trace;
-- * core/canonical: `LineSearch.profile` and `IsBacktrackingLineSearchStep`;
-- * bridge/view: the derived theorem `toIsBacktrackingLineSearchStep` packaging the finite
--   Armijo trace as the canonical least-index backtracking owner.

#check @_root_.armijoBacktrackingAccepts

#check @_root_.armijoBacktrackingAccepts_iff

#check @_root_.IsBacktrackingArmijoLineSearchStep

/-- A backtracking Armijo witness is proposition-valued, hence subsingleton. -/
instance isBacktrackingArmijoLineSearchStepSubsingleton
    (f : E → ℝ) (xk gk dk : E) (ρ l u : ℝ) (ωs : List ℝ) :
    Subsingleton (IsBacktrackingArmijoLineSearchStep f xk gk dk ρ l u ωs) := inferInstance

#check @_root_.isBacktrackingArmijoLineSearchStep_iff

namespace IsBacktrackingArmijoLineSearchStep

#check @_root_.IsBacktrackingArmijoLineSearchStep.toIsBacktrackingStepSequence

#check @_root_.IsBacktrackingArmijoLineSearchStep.toIsBacktrackingLineSearchStep

#check @_root_.IsBacktrackingArmijoLineSearchStep.acceptedStep_pos

#check @_root_.IsBacktrackingArmijoLineSearchStep.accepts

#check @_root_.IsBacktrackingArmijoLineSearchStep.not_accepts_of_lt

#check @_root_.IsBacktrackingArmijoLineSearchStep.isLeastAcceptedIndex

end IsBacktrackingArmijoLineSearchStep

end Armijo

section TrialPoint

variable {E : Type} [Add E] [SMul ℝ E]

namespace IsBacktrackingArmijoLineSearchStep

#check @_root_.IsBacktrackingArmijoLineSearchStep.acceptedTrialPoint_eq

end IsBacktrackingArmijoLineSearchStep

end TrialPoint
