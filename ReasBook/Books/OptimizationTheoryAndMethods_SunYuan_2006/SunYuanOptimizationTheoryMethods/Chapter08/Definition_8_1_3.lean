/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import ReasLib.Topology.Order.LocalMinOn
import ReasLib.Topology.MetricSpace.LocalMinOn

open scoped Topology

section ConstrainedLocalMinOn

variable {X : Type*} [TopologicalSpace X]
variable {α : Type*} [Preorder α]

-- Domain sampling:
-- * primary domain: constrained local extrema on subset neighborhoods in topological spaces
-- * source-facing owner: `IsConstrainedLocalMinOn`
-- * core/canonical owner: mathlib's `IsLocalMinOn`
-- * related declarations inspected:
--   `IsLocalMinOn`, `IsLocalMinOn.isLocalMin`, `nhdsWithin_insert`,
--   `ConstrainedOptimizationProblem.IsGlobalMinimizer`,
--   `IsStrictLocalMin` from `Chapter01/Definition_1_4_1`
-- * layer triage: source-facing owner adds feasibility to the topological neighborhood-filter
--   owner `IsLocalMinOn`,
--   with metric closed-ball formulations kept as bridge API below
-- * primitive data: feasibility together with the canonical local-minimum owner, and for the
--   strict notion eventual strict inequality on `𝓝[s \ {a}] a`
-- * derived API kept here: bridges to the canonical local-minimum owner and metric-ball
--   formulations

/- Core/canonical owner for local minima on a set. The source-facing constrained notion below adds
the feasibility clause that the textbook includes. -/
#check IsLocalMinOn

#check @_root_.IsConstrainedLocalMinOn

#check @_root_.isConstrainedLocalMinOn_iff

#check @_root_.IsConstrainedLocalMinOn.mem

#check @_root_.IsConstrainedLocalMinOn.isLocalMinOn

#check @_root_.IsStrictLocalMinOn

#check @_root_.isStrictLocalMinOn_iff

#check @_root_.IsStrictLocalMinOn.mem

#check @_root_.IsStrictLocalMinOn.eventually_lt

#check @_root_.IsStrictLocalMinOn.isLocalMinOn

#check @_root_.IsStrictLocalMinOn.isConstrainedLocalMinOn

end ConstrainedLocalMinOn

section Chapter08Definition813

variable {X : Type*} [PseudoMetricSpace X]
variable {α : Type*} [Preorder α]

#check @_root_.isConstrainedLocalMinOn_iff_exists_forall_mem_closedBall

#check @_root_.isStrictLocalMinOn_iff_exists_forall_mem_closedBall

end Chapter08Definition813
