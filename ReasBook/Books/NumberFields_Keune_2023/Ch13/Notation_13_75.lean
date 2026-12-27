/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_74_RayClassCoeff
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K]

namespace Modulus

section NumberField

variable [NumberField K]

noncomputable def rayClassCountLe (𝔪 : Modulus K) (C : 𝔪.RayClassGroup) (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.Icc 1 N, rayClassCoeff 𝔪 C n

def rayClassIdealsLe (𝔪 : Modulus K) (C : 𝔪.RayClassGroup) (N : ℕ) :
    Set ((Ideal (𝓞 K))⁰) :=
  {𝔞 | Ideal.absNorm (𝔞 : Ideal (𝓞 K)) ≤ N ∧
    ∃ h : FractionalIdeal.mk0 K 𝔞 ∈ 𝔪.coprimeSubgroup, idealClass 𝔪 𝔞 h = C}

theorem mem_rayClassIdealsLe_iff (𝔪 : Modulus K) (C : 𝔪.RayClassGroup) (N : ℕ)
    (𝔞 : (Ideal (𝓞 K))⁰) :
    𝔞 ∈ rayClassIdealsLe 𝔪 C N ↔
      Ideal.absNorm (𝔞 : Ideal (𝓞 K)) ≤ N ∧
        ∃ h : FractionalIdeal.mk0 K 𝔞 ∈ 𝔪.coprimeSubgroup, idealClass 𝔪 𝔞 h = C :=
  Iff.rfl

end NumberField

end Modulus

end NumberField
