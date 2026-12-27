/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_47_Inertia

@[expose] public noncomputable section
universe u v w
namespace NFLocal
set_option backward.isDefEq.respectTransparency false

open IsLocalRing
set_option maxHeartbeats 1200000 in
lemma inertia_degree (A B : Type*) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)] [Module.IsTorsionFree A B]
    (F E : Type*) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [Algebra A F] [IsFractionRing A F] [Algebra B E] [IsFractionRing B E]
    [Algebra A E] [IsScalarTower A F E] [IsScalarTower A B E]
    (D : Type*) [Group D] [Finite D] [MulSemiringAction D B] [IsGaloisGroup D A B]
    [Finite (ResidueField B)] :
    Nat.card ((maximalIdeal B).inertia D) = (maximalIdeal B).ramificationIdx A := by
  haveI : Algebra.IsIntegral A B := IsGaloisGroup.isInvariant.isIntegral A B D
  letI : IsIntegralClosure B A E := IsIntegralClosure.of_isIntegrallyClosedIn
  haveI : Module.Finite A B := IsIntegralClosure.finite A F E B
  haveI : Finite (ResidueField A) := Finite.of_injective (algebraMap (ResidueField A)
    (ResidueField B)) (algebraMap (ResidueField A) (ResidueField B)).injective
  haveI : Finite (A ⧸ maximalIdeal A) := inferInstanceAs (Finite (ResidueField A))
  haveI : Finite (maximalIdeal A).ResidueField :=
    Finite.of_surjective _ (maximalIdeal A).bijective_algebraMap_quotient_residueField.surjective
  haveI : Module.Flat A B := inferInstance
  rw [Ideal.card_inertia_eq_ramificationIdxIn (maximalIdeal A),
    Ideal.ramificationIdxIn_eq_ramificationIdx (maximalIdeal A) (maximalIdeal B) D]

end NFLocal
