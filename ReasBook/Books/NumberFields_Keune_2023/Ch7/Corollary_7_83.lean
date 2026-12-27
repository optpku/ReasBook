/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.Ideal.Pointwise
public import NumberFields_Keune_2023.Ch7.Remark_7_81

/-! # Corollary 7.47 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Pointwise

namespace Ideal

universe v w x

variable {K : Type v} {L : Type w} {S : Type x}
  [Field K] [Field L] [Algebra K L] [CommRing S] [MulSemiringAction Gal(L/K) S]

theorem fixedField_stabilizer_map_restrictNormalHom (q : Ideal S)
    (L' : IntermediateField K L) [IsGalois K L'] :
    IntermediateField.lift
        (IntermediateField.fixedField
          ((MulAction.stabilizer Gal(L/K) q).map (AlgEquiv.restrictNormalHom L'))) =
      IntermediateField.fixedField (MulAction.stabilizer Gal(L/K) q) ⊓ L' := by
  exact (InfiniteGalois.restrict_fixedField _ _).symm

theorem fixedField_inertia_map_restrictNormalHom (q : Ideal S)
    (L' : IntermediateField K L) [IsGalois K L'] :
    IntermediateField.lift
        (IntermediateField.fixedField
          ((q.inertia Gal(L/K)).map (AlgEquiv.restrictNormalHom L'))) =
      IntermediateField.fixedField (q.inertia Gal(L/K)) ⊓ L' := by
  exact (InfiniteGalois.restrict_fixedField _ _).symm

end Ideal
