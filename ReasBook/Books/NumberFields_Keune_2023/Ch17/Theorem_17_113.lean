/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Theorem_17_113_Characters
public import NumberFields_Keune_2023.Ch17.Theorem_17_113_IntegralBasis
public import Mathlib.RingTheory.IsAdjoinRoot

/-! # Theorem 17.50 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberFieldText.Ch17

universe u

open scoped BigOperators
open NumberField.LocalField UniqueFactorizationMonoid

theorem local_discriminant_exponent_eq_sum_character_conductors
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]
    [ValuativeRel F] [ValuativeRel E] [TopologicalSpace F] [TopologicalSpace E]
    [IsNonarchimedeanLocalField F] [IsNonarchimedeanLocalField E]
    [(ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E)]

    [IsDedekindDomain (ValuativeRel.valuation F).valuationSubring]
    [IsFractionRing (ValuativeRel.valuation F).valuationSubring F]
    [a : Algebra (ValuativeRel.valuation F).valuationSubring E]
    [IsScalarTower (ValuativeRel.valuation F).valuationSubring F E]
    [Fintype (Gal(E/F) →* ℂˣ)] :
    let A := (ValuativeRel.valuation F).valuationSubring
    let p := IsLocalRing.maximalIdeal A
    (normalizedFactors (Ideal.discriminant A F E)).count p =
      ∑ χ : Gal(E/F) →* ℂˣ,
        (normalizedFactors (characterConductor (F := F) (E := E) χ)).count p := by
  let R := (ValuativeRel.valuation F).valuationSubring
  have ha : a = ((algebraMap F E).comp (algebraMap R F)).toAlgebra :=
    Algebra.algebra_ext _ _ (fun r => IsScalarTower.algebraMap_apply R F E r)
  subst a
  letI := NumberField.Ramification.Restriction.field_dvr E
  letI := NumberField.Ramification.Restriction.integral_torsionFree F E
  letI := moduleFinite_canonical_integer (F:=F) (E:=E)
  obtain ⟨x,hx⟩ := exists_adjoin_eq_top_canonical_integer (F:=F) (E:=E)
  let b := (IsAdjoinRootMonic.mkOfAdjoinEqTop (Algebra.IsIntegral.isIntegral x) hx).powerBasis
  exact (NumberField.Ramification.LocalFormula.discr_count F E b).trans
    (NumberField.Ramification.LocalFormula.sum_conductors F E).symm

end NumberFieldText.Ch17
