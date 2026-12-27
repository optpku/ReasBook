/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch3.Remark_3_40_GaloisIdeal

/-! # Proposition 3.21 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped NumberField nonZeroDivisors

namespace NumberField

universe u

variable {K : Type u} [Field K] [NumberField K] [IsGalois ℚ K]

theorem span_absNorm_eq_prod_galoisConj (I : (Ideal (𝓞 K))⁰) :
    Ideal.span {(Ideal.absNorm (I : Ideal (𝓞 K)) : 𝓞 K)} =
      ∏ σ : Gal(K/ℚ), (idealMapAut (σ : K ≃ₐ[ℚ] K) I : Ideal (𝓞 K)) :=
  span_absNorm_eq_prod_idealMapAut I

theorem span_absNorm_eq_prod_galoisConj_of_isPrime (P : (Ideal (𝓞 K))⁰)
    (hP : (P : Ideal (𝓞 K)).IsPrime) :
    Ideal.span {(Ideal.absNorm (P : Ideal (𝓞 K)) : 𝓞 K)} =
      ∏ σ : Gal(K/ℚ), (idealMapAut (σ : K ≃ₐ[ℚ] K) P : Ideal (𝓞 K)) :=
  span_absNorm_eq_prod_galoisConj P

end NumberField
