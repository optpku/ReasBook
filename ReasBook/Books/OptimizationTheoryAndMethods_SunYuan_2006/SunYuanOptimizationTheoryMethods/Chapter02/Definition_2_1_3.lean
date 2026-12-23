/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Data.Real.Basic
import Mathlib.Order.Monotone.Basic
import ReasLib.Order.Unimodal

-- Semantic recall: `lean_leansearch` surfaced `StrictAntiOn` and `StrictMonoOn`
-- as the canonical mathlib predicates for strict monotonicity on intervals, so
-- this item packages the textbook's unimodality terminology around that API.

universe u v

variable {α : Type u} {β : Type v} [Preorder α] [Preorder β]

section

#check @_root_.unimodalOn

#check @_root_.unimodalOn.exists_turningPoint

#check @_root_.unimodalOn_iff

end
