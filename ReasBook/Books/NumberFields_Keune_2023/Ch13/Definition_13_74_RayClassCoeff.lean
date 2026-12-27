/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Solution_13_90_RayClassPartialZeta

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K]

namespace Modulus

section NumberField

variable [NumberField K]

noncomputable def rayClassCoeff (𝔪 : Modulus K) (C : 𝔪.RayClassGroup) (n : ℕ) : ℕ :=
  Nat.card
    {𝔞 : (Ideal (𝓞 K))⁰ //
      Ideal.absNorm (𝔞 : Ideal (𝓞 K)) = n ∧
        ∃ h : FractionalIdeal.mk0 K 𝔞 ∈ 𝔪.coprimeSubgroup, idealClass 𝔪 𝔞 h = C}

end NumberField

end Modulus

end NumberField
