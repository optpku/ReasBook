/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Topology.MetricSpace.Holder
import ReasLib.Topology.MetricSpace.Holder

open scoped Topology NNReal ENNReal

-- Semantic recall: `HolderOnWith`, `holderOnWith_one`, and
-- `HolderOnWith.continuousOn` are the canonical mathlib Hölder owners for fixed parameters.
-- The textbook definition below is source-facing and existential in those parameters, so it is
-- kept as a thin bridge on top of that owner. The local-at-a-point notion is also phrased through
-- `HolderOnWith` on a neighborhood within the set, rather than re-stating the same inequality
-- entrywise.

variable {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]

#check @_root_.HolderContinuousOn

#check @_root_.instDecidableHolderContinuousOn

#check @_root_.holderContinuousOn_iff

#check @_root_.LipschitzOnWith.holderContinuousOn

#check @_root_.HolderContinuousOn.continuousOn

/- When `p = 1`, the Hölder condition is exactly the usual `γ`-Lipschitz condition on `D`; this
is the existing mathlib theorem `holderOnWith_one`. -/
#check holderOnWith_one

#check @_root_.HolderContinuousWithinAt

#check @_root_.instDecidableHolderContinuousWithinAt

#check @_root_.holderContinuousWithinAt_iff

#check @_root_.HolderContinuousWithinAt.continuousWithinAt

#check @_root_.HolderContinuousOn.holderContinuousWithinAt
