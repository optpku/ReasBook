/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

@[expose] public section

universe u v v'

open Module

open scoped NumberField

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

def IsIntegralBasis {ι : Type v} (b : Basis ι ℚ K) : Prop :=
  Submodule.span ℤ (Set.range b) = (integralClosure ℤ K).toSubmodule

end NumberField
