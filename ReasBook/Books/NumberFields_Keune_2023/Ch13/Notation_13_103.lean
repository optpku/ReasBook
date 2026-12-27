/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Theorem_13_101
public import NumberFields_Keune_2023.Ch13.Lemma_13_24_Modulus
public import Mathlib.FieldTheory.Galois.Abelian

@[expose] public section

open scoped BigOperators

universe u

namespace NumberField.ArtinAtModulus

noncomputable def extensionConductorViaNormCharacters
    (K L : Type u) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L] : Modulus K := by
  classical
  letI : Finite (NormTrivialPrimitiveCharacter K L) :=
    (finite_normTrivialPrimitiveCharacter_and_card_le_finrank K L).1
  letI := Fintype.ofFinite (NormTrivialPrimitiveCharacter K L)
  exact Finset.univ.sup (fun χ : NormTrivialPrimitiveCharacter K L ↦ χ.level)

end NumberField.ArtinAtModulus
