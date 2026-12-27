/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Notation_13_15_Localization
public import NumberFields_Keune_2023.Ch13.Proposition_13_32_ResidueClassGroup
public import NumberFields_Keune_2023.Ch13.Proposition_13_19_ResidueReduction

/-! # Lemma 13.4 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

namespace NumberField.Modulus

universe u

variable {K : Type u} [Field K] [NumberField K]

/-- For a modulus with no infinite part, the residue units are isomorphic
to the local unit group modulo the elements congruent to one. -/
theorem nonempty_residueUnits_equiv_localUnitQuotient
    (I : Ideal (𝓞 K)) (hI : I ≠ ⊥) :
    Nonempty ((𝓞 K ⧸ I)ˣ ≃* (ofIdeal I hI).residueClassGroup) := by
  let 𝔪 := ofIdeal I hI
  have h : 𝔪.oneModSubgroup.subgroupOf 𝔪.primeToSubgroup = (primeToResidueUnits 𝔪).ker := by
    ext α
    exact (primeToResidueUnits_eq_one_iff 𝔪 α).symm.trans (by rfl)
  exact ⟨((QuotientGroup.quotientMulEquivOfEq h).trans
    (QuotientGroup.quotientKerEquivOfSurjective (primeToResidueUnits 𝔪) (primeToResidueUnits_surjective 𝔪))).symm⟩

end NumberField.Modulus
