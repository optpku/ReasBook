/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

universe u

namespace QuotientGroup

variable {G : Type u} [Group G]

instance instMulActionRightRel (H : Subgroup G) :
    MulAction Gᵐᵒᵖ (Quotient (QuotientGroup.rightRel H)) where
  smul τ :=
    (Quotient.map' (fun σ : G ↦ σ * MulOpposite.unop τ) fun a b h ↦ by
      apply QuotientGroup.rightRel_apply.mpr
      simpa [mul_inv_rev, mul_assoc] using (QuotientGroup.rightRel_apply.mp h) :
      Quotient (QuotientGroup.rightRel H) → Quotient (QuotientGroup.rightRel H))
  one_smul := by
    intro q
    induction q using Quotient.inductionOn' with
    | _ a => exact congrArg Quotient.mk'' (mul_one a)
  mul_smul := by
    intro u v q
    induction q using Quotient.inductionOn' with
    | _ a => exact congrArg Quotient.mk'' (mul_assoc a v.unop u.unop).symm

@[simp]
theorem rightRel_smul_mk (H : Subgroup G) (σ τ : G) :
    MulOpposite.op τ • (Quotient.mk'' σ : Quotient (QuotientGroup.rightRel H)) =
      (Quotient.mk'' (σ * τ) : Quotient (QuotientGroup.rightRel H)) := rfl

end QuotientGroup
