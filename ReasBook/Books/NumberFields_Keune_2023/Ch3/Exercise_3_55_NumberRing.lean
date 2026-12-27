/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Module.Lattice
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic

@[expose] public section

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

class IsNumberRing (R : Subring K) : Prop where

  finite : Module.Finite ℤ R

  span_eq_top : Submodule.span ℚ (R : Set K) = ⊤

end NumberField
