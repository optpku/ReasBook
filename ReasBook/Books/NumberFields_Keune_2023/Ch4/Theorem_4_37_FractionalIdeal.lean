/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import NumberFields_Keune_2023.Ch4.Lemma_4_36_Lattice
public import Mathlib.Data.Real.Basic

@[expose] public section

noncomputable section

open scoped Pointwise

namespace RealQuadratic

def IsFractionalIdealOf (S : Subalgebra ℤ ℝ) (N : Submodule ℤ ℝ) : Prop :=
  S.toSubmodule * N ≤ N ∧ ∃ β : ℝ, β ≠ 0 ∧ β • N ≤ S.toSubmodule

end RealQuadratic
