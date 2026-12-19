/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Order.Filter.Extr
import ReasLib.Order.Minimizer

section Chapter01Definition142

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

/- Chapter01 Definition 1.4.2 (1): the canonical owner for an unconstrained global minimizer of
`f : Point → ℝ` at `xStar` is `IsMinOn f Set.univ xStar`. The exact pointwise characterization is
already the mathlib theorem `isMinOn_univ_iff`, so this item is a direct canonical recall rather
than a new local wrapper.

Core/canonical owner:
- `IsMinOn f Set.univ xStar`

Derived API already available in mathlib:
- `isMinOn_univ_iff`
-/
#check (IsMinOn : (Point → ℝ) → Set Point → Point → Prop)
#check isMinOn_univ_iff

/-
Chapter01 Definition 1.4.2 (2) is best organized around the source-facing owner “strict
minimization on a set”, with the unconstrained strict global notion obtained by specializing to
`Set.univ`.

Source-facing owner:
- `IsStrictMinOn f s a`

Chapter 1 global specialization:
- `IsStrictMinOn f Set.univ xStar`
- `isStrictMinOn_univ_iff`
-/
section StrictMinOn

variable {α : Type*} {β : Type*} [Preorder β]

#check @_root_.IsStrictMinOn

#check @_root_.isStrictMinOn_iff

#check @_root_.IsStrictMinOn.isMinOn

#check @_root_.isStrictMinOn_univ_iff

end StrictMinOn

end Chapter01Definition142
