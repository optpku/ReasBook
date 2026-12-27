/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Ring.Basic

@[expose] public section

noncomputable section

namespace ResidueNorm

universe u

variable (k : Type u) [Field k]

def reduction (l : ℕ) [ExpChar k l] (a b : k) : k →+ k :=
  AddMonoidHom.mulLeft b + (AddMonoidHom.mulLeft a).comp (frobenius k l).toAddMonoidHom

variable (l : ℕ) [ExpChar k l]

/-- The reduction of the norm is given on elements by the formula `x ↦ b * x + a * x ^ l`. -/
@[simp]
theorem reduction_apply (a b x : k) :
    reduction k l a b x = b * x + a * x ^ l := by rfl

/-- The kernel of the reduction of the norm is exactly the root set of the polynomial
`b * X + a * X ^ l`, i.e. the elements `x` with `b * x + a * x ^ l = 0`. -/
theorem mem_ker_iff (a b x : k) :
    x ∈ (reduction k l a b).ker ↔ b * x + a * x ^ l = 0 := by rfl

end ResidueNorm
