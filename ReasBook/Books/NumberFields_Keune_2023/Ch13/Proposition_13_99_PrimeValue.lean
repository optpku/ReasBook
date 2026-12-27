/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53_DirichletCharacter
public import Mathlib.RingTheory.Ideal.Maximal

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

noncomputable def DirichletChar.valueAt {𝔪 : Modulus K} (χ : DirichletChar K 𝔪)
    (I : 𝔪.coprimeSubgroup) : ℂˣ :=
  χ (RayClassGroup.mk 𝔪 I)

def DirichletChar.IsTrivialAtPrime {𝔪 : Modulus K} (χ : DirichletChar K 𝔪)
    (p : Ideal (𝓞 K)) : Prop :=
  ∃ I : 𝔪.coprimeSubgroup,
    ((I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) : FractionalIdeal (𝓞 K)⁰ K) =
        (p : FractionalIdeal (𝓞 K)⁰ K) ∧
      valueAt χ I = 1

def trivialPrimes {𝔪 : Modulus K} (X : Subgroup (DirichletChar K 𝔪)) : Set (Ideal (𝓞 K)) :=
  {p | p.IsMaximal ∧ ∀ χ ∈ X, χ.IsTrivialAtPrime p}

end Modulus

end NumberField
