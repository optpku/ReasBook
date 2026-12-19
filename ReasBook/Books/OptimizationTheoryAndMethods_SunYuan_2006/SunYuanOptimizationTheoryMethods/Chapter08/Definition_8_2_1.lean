/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Normed.Module.Basic
import ReasLib.Optimization.Optimality.FeasibleDirection

section Chapter08Definition821

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

-- Semantic recall hits verified for this item: mathlib's canonical infinitesimal-set owner is
-- `tangentConeAt`, and `mem_tangentConeAt_of_segment_subset` shows the expected bridge from small
-- feasible segments. This source item is kept as the faithful ray-based predicate and its
-- associated set of directions.

#check @_root_.IsFeasibleDirectionAt

#check @_root_.isFeasibleDirectionAt_iff

#check @_root_.IsFeasibleDirectionAt.mem

#check @_root_.IsFeasibleDirectionAt.eventually_mem_nhdsWithin

#check @_root_.feasibleDirections

#check @_root_.mem_feasibleDirections_iff

variable [TopologicalSpace E] [ContinuousSMul ℝ E]

#check @_root_.IsFeasibleDirectionAt.mem_tangentConeAt

#check @_root_.feasibleDirections_subset_tangentConeAt

end Chapter08Definition821
