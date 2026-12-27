/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Notation_7_101
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.Basic

@[expose] public section

open QuotientGroup (rightRel)

universe u

namespace QuotientGroup

variable {G : Type u} [Group G]

theorem stabilizer_mk_rightCoset (H Z : Subgroup G) (σ : G) :
    MulAction.stabilizer Z.op (Quotient.mk'' σ : Quotient (rightRel H)) =
      (H.map (MulAut.conj σ⁻¹) ⊓ Z).op.subgroupOf Z.op := by
  ext ρ
  change (Quotient.mk'' (σ * ρ.val.unop) : Quotient (rightRel H)) = Quotient.mk'' σ ↔
    ρ.val.unop ∈ H.map (MulAut.conj σ⁻¹).toMonoidHom ⊓ Z
  rw [eq_comm, Quotient.eq'', rightRel_apply, Subgroup.mem_inf, Subgroup.mem_map_equiv]
  simpa [MulAut.conj_apply, ρ.property] using
    (and_iff_left (show ρ.val.unop ∈ Z from ρ.property)).symm

theorem orbit_ncard_eq_relIndex (H Z : Subgroup G) [Z.FiniteIndex] (σ : G) :
    (MulAction.orbit Z.op (Quotient.mk'' σ : Quotient (rightRel H))).ncard =
      (H.map (MulAut.conj σ⁻¹) ⊓ Z).relIndex Z := by
  rw [← MulAction.index_stabilizer, stabilizer_mk_rightCoset]
  let U := H.map (MulAut.conj σ⁻¹) ⊓ Z
  have hop (V : Subgroup G) : V.map (MulEquiv.inv' G).toMonoidHom = V.op := by
    ext x
    rw [Subgroup.mem_map_equiv]
    change x.unop⁻¹ ∈ V ↔ x.unop ∈ V
    exact V.inv_mem_iff
  change U.op.relIndex Z.op = U.relIndex Z
  rw [← hop U, ← hop Z]
  exact Subgroup.relIndex_map_map_of_injective U Z (MulEquiv.inv' G).injective

end QuotientGroup
