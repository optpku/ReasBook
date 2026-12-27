/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Algebra.Bilinear
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

@[expose] public section

noncomputable section

universe u v

open Polynomial

namespace Algebra

variable {K : Type u} {L : Type v} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]

def charpoly (K : Type u) {L : Type v} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] : L → K[X] :=
  fun α ↦ LinearMap.charpoly (Algebra.lmul K L α)

theorem charpoly_apply (α : L) : charpoly K α = LinearMap.charpoly (Algebra.lmul K L α) :=
  rfl

end Algebra
