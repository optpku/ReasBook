/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch11.Corollary_11_21_Criterion
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import NumberFields_Keune_2023.Ch11.Theorem_11_19
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Corollary 11.13 · Keune, *Number Fields* -/

@[expose] public section

open scoped WithZero

namespace NumberField.LocalField

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1200000 in

theorem existsUnique_unramified_intermediateField_finrank
    (F : Type*) [Field F] [CharZero F]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (vF : Valuation F ℤᵐ⁰) [vF.Compatible] (hF : Function.Surjective vF)
    (n : ℕ) (hn : 0 < n) :
    ∃! E : IntermediateField F (AlgebraicClosure F),
      Module.finrank F E = n ∧ IsUnramifiedForNormalizedValuation (E := E) vF := by
  classical
  let A := vF.valuationSubring
  haveI := NFLift.dvr vF vF hF
  haveI := NFLift.complete vF
  haveI : Finite (IsLocalRing.ResidueField vF.valuationSubring) := by
    rw [(Valuation.isEquiv_iff_valuationSubring _ _).mp
      (ValuativeRel.isEquiv vF (ValuativeRel.valuation F))]
    exact inferInstanceAs (Finite (IsLocalRing.ResidueField (ValuativeRel.valuation F).integer))
  let q := Nat.card (IsLocalRing.ResidueField A)
  let m := q^n - 1
  have hq : 1 < q := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  haveI : NeZero m := ⟨Nat.sub_ne_zero_of_lt (one_lt_pow₀ hq hn.ne')⟩
  haveI : NeZero (m:F) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne _)⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (AlgebraicClosure F) m
  let K := IntermediateField.adjoin F {ζ}
  haveI : FiniteDimensional F K :=
    IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ζ)
  refine ⟨K,(NFLift.criterion vF hF K n hn).mp
    (hζ.intermediateField_adjoin_isCyclotomicExtension F),?_⟩
  intro L hL
  haveI : FiniteDimensional F L := Module.finite_of_finrank_pos (hL.1.symm ▸ hn)
  exact (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin m F
    (AlgebraicClosure F) L hζ).mp ((NFLift.criterion vF hF L n hn).mpr hL)

end NumberField.LocalField
