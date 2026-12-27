/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Span.Defs

@[expose] public section

noncomputable section

open scoped Pointwise

namespace RealQuadratic

def latticeSpan (x y : ℝ) : Submodule ℤ ℝ := Submodule.span ℤ ({x, y} : Set ℝ)

def IsIdealOf (S : Subalgebra ℤ ℝ) (N : Submodule ℤ ℝ) : Prop :=
  N ≤ S.toSubmodule ∧ S.toSubmodule * N ≤ N

end RealQuadratic
