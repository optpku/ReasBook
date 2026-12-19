/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import SunYuanOptimizationTheoryMethods.Chapter08.Definition_8_1_3
import ReasLib.Topology.MetricSpace.LocalMinOn

section Chapter08Definition814

variable {X : Type*} [PseudoMetricSpace X]
variable {α : Type*} [Preorder α]

-- Domain sampling:
-- * primary domain: constrained local minima in metric spaces
-- * source-facing owner reused from `Definition_8_1_3`: `IsConstrainedLocalMinOn`
-- * core/canonical owner: `IsLocalMinOn`
-- * inspected related declarations:
--   `IsLocalMinOn` / `IsLocalMinOn.on_subset` in `Mathlib.Topology.Order.LocalExtr`
--   `IsStrictLocalMin` in `Chapter01/Definition_1_4_1`
--   `isConstrainedLocalMinOn_iff_exists_forall_mem_closedBall` in `Chapter08/Definition_8_1_3`
-- * layer triage: source-facing owner built from the Chapter 8 constrained-local-minimum owner
--   and the canonical core owner `IsLocalMinOn`
-- * primitive data here: constrained local minimality at `xStar` and the isolation
--   radius/uniqueness clause
-- * derived API here: accessors recovering feasibility and the canonical local-minimum owner

#check @_root_.IsIsolatedLocalMinOn

#check @_root_.isIsolatedLocalMinOn_iff

#check @_root_.IsIsolatedLocalMinOn.mem

#check @_root_.IsIsolatedLocalMinOn.isLocalMinOn

#check @_root_.IsIsolatedLocalMinOn.isolated

end Chapter08Definition814
