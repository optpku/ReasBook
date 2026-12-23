/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Data.Real.Basic
import ReasLib.Optimization.SublevelSet

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap02/InitialSublevelSet.lean
The initial sublevel set `{y | f y ≤ f x0}` attached to the starting point `x0`.
-/
#check (_root_.initialSublevelSet : ∀ {E : Type u} (f : E → ℝ) (x0 : E), Set E)

/- Membership in `initialSublevelSet f x0` is exactly the inequality `f y ≤ f x0`. -/
#check (_root_.mem_initialSublevelSet :
  ∀ {E : Type u} {f : E → ℝ} {x0 y : E}, y ∈ initialSublevelSet f x0 ↔ f y ≤ f x0)
