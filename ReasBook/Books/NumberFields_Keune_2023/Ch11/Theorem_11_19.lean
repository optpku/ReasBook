/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Theorem_11_19_Total
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import Mathlib.RingTheory.Valuation.Extension

/-! # Theorem 11.11 · Keune, *Number Fields* -/

@[expose] public section

open scoped WithZero

namespace NumberField.LocalField

/-- For a finite extension of a local field with a normalized discrete valuation,
unramifiedness means that the same normalized valuation extends to the larger field.
The residue fields of a local field extension are finite and hence perfect. -/
def IsUnramifiedForNormalizedValuation {F E : Type*} [Field F] [Field E] [Algebra F E]
    (vF : Valuation F ℤᵐ⁰) : Prop :=
  ∃ vE : Valuation E ℤᵐ⁰, Function.Surjective vE ∧
    ∀ x : F, vE (algebraMap F E x) = vF x

open NFLift
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1800000 in

theorem rootsOfUnity_adjoin_maximal_unramified
    {F E : Type*} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    (vF : Valuation F ℤᵐ⁰) (vE : Valuation E ℤᵐ⁰)
    [vF.HasExtension vE] [vF.Compatible] [vE.Compatible]
    (hF : Function.Surjective vF) (hE : Function.Surjective vE)
    [Finite (IsLocalRing.ResidueField vE.valuationSubring)] :
    let q := Nat.card (IsLocalRing.ResidueField vE.valuationSubring)
    let U := IntermediateField.adjoin F
      (Set.range fun ζ : rootsOfUnity (q - 1) E ↦ ((ζ : Eˣ) : E))
    IsUnramifiedForNormalizedValuation (E := U) vF ∧
      (∀ K : IntermediateField F E, IsUnramifiedForNormalizedValuation (E := K) vF → K ≤ U) ∧
      ∃ vU : Valuation U ℤᵐ⁰, Function.Surjective vU ∧
        (∀ x : F, vU (algebraMap F U x) = vF x) ∧
        (∀ x : U, vE (x : E) = (vU x) ^ Module.finrank U E) := by
  classical
  let A := vF.valuationSubring
  let C := vE.valuationSubring
  haveI := dvr vF vF hF
  haveI := dvr vE vE hE
  haveI := complete vF
  haveI := complete vE
  haveI := NumberField.LocalField.moduleFinite_valuationIntegers vF vE
  haveI : IsFractionRing C E := inferInstanceAs (IsFractionRing vE.integer E)
  let n := Nat.card (IsLocalRing.ResidueField C) - 1
  haveI : NeZero n :=
    ⟨Nat.sub_ne_zero_of_lt (Finite.one_lt_card_iff_nontrivial.mpr inferInstance)⟩
  obtain ⟨z,hz,hr⟩ := primitive_lift C
  have he : IsPrimitiveRoot (z : E) n := hz.map_of_injective (IsFractionRing.injective C E)
  let U := IntermediateField.adjoin F
    (Set.range fun ζ : rootsOfUnity n E ↦ ((ζ : Eˣ) : E))
  have hu : U = IntermediateField.adjoin F {(z:E)} := root_field he
  haveI : IsCyclotomicExtension {n} F U := by
    rw [hu]
    exact he.intermediateField_adjoin_isCyclotomicExtension F
  have hmem : (z:E) ∈ U := hu.symm ▸ IntermediateField.mem_adjoin_simple_self F _
  obtain ⟨t,ht,hx,hpow⟩ := ramified_top vF vE hF hE hr U hmem
  refine ⟨⟨t,ht,hx⟩,?_,⟨t,ht,hx,hpow⟩⟩
  rintro K ⟨w,hw,hwx⟩
  exact NFLift.maximal vF vE hF U K w hw hwx

end NumberField.LocalField
