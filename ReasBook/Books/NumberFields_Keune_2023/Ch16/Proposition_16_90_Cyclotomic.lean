/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Pairing
public import NumberFields_Keune_2023.Ch16.Proposition_16_90_Fifth
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public noncomputable section
universe u
open scoped WithZero
open IsDedekindDomain
namespace GaussianInt.Quartic
set_option backward.isDefEq.respectTransparency false
local notation "ℓ" => NumberField.gaussianLambda
local notation "ι₄" => (Zsqrtd.sqrtd : GaussianInt)

open LocalField IsLocalRing
attribute [local instance] char_zero

set_option maxHeartbeats 2000000 in
lemma cyclotomic_layer :
    ∃ (U : IntermediateField LambdaField (AlgebraicClosure LambdaField))
      (d : FiniteDimensional LambdaField U) (g : IsAbelianGalois LambdaField U),
      letI := d
      letI := g
      ∃ z : U, IsPrimitiveRoot z 5 ∧ ∀ a : LambdaFieldˣ,
        (LocalField.valuation LambdaField a = 0 → action U a = 1) ∧
        (LocalField.valuation LambdaField a = 1 → action U a z = z^2) := by
  let Ω := AlgebraicClosure LambdaField
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Ω 5
  let U := IntermediateField.adjoin LambdaField {ζ}
  letI : IsCyclotomicExtension {5} LambdaField U :=
    hζ.intermediateField_adjoin_isCyclotomicExtension LambdaField
  letI : FiniteDimensional LambdaField U :=
    IsCyclotomicExtension.finiteDimensional {5} LambdaField U
  letI : IsAbelianGalois LambdaField U :=
    IsCyclotomicExtension.isAbelianGalois {5} LambdaField U
  let z : U := ⟨ζ, IntermediateField.mem_adjoin_simple_self _ _⟩
  have hz : IsPrimitiveRoot z 5 :=
    IsPrimitiveRoot.of_map_of_injective (f := U.val) (ζ := z) hζ U.val.injective
  have hg : IntermediateField.adjoin LambdaField ({z} : Set U) = ⊤ := by
    apply IntermediateField.map_injective U.val
    rw [IntermediateField.adjoin_map,Set.image_singleton]
    exact (IntermediateField.lift_top LambdaField U).symm
  obtain ⟨v,t,hl,he⟩ := NFArtin.extend LambdaField U
  letI := v
  letI := t
  letI := hl
  letI := he
  let O := (ValuativeRel.valuation LambdaField).valuationSubring
  have hA : O = ΛO := (Valuation.isEquiv_iff_valuationSubring _ _).mp
    (ValuativeRel.isEquiv (ValuativeRel.valuation LambdaField) Λv)
  have hq : Nat.card (ResidueField O) = 2 := by rw [hA]; exact residue_two
  have hp : ((5:ℕ):ResidueField O) ≠ 0 := by
    rw [hA]
    exact fun h => (by decide : ¬2 ∣ 5) ((CharP.cast_eq_zero_iff (ResidueField ΛO) 2 5).mp h)
  obtain ⟨φ,hφ,hzφ⟩ := NFTame.fifth_frobenius hq hp z hz.pow_eq_one hg
  refine ⟨U,inferInstance,inferInstance,z,hz,fun a => ⟨fun h => ?_,fun h => ?_⟩⟩
  · rw [artin.frobenius U φ hφ,h,zpow_zero]
  · rw [artin.frobenius U φ hφ,h,zpow_one,hzφ]

end GaussianInt.Quartic
