/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_112
public import NumberFields_Keune_2023.Ch13.Notation_13_103
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

universe u

namespace NumberField.ArtinAtModulus

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

theorem containsRamifiedPrimes_of_isArtinModulusFor
    (Φ : GeneralizedArtinMap K L) (m : Modulus K) (hm : IsArtinModulusFor Φ m) :
    ContainsRamifiedPrimes m L := hm.choose

end NumberField.ArtinAtModulus
