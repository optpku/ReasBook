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

open scoped Classical in

noncomputable def dirichletCharCoeff (𝔪 : Modulus K) (χ : DirichletChar K 𝔪) :
    (Ideal (𝓞 K))⁰ → ℂ :=
  fun 𝔞 =>
    if h : FractionalIdeal.mk0 K 𝔞 ∈ 𝔪.coprimeSubgroup then (χ (idealClass 𝔪 𝔞 h) : ℂ) else 0

open scoped Classical in

noncomputable def dirichletCharLSeries (𝔪 : Modulus K) (χ : DirichletChar K 𝔪) (s : ℂ) : ℂ :=
  ∑' 𝔞 : (Ideal (𝓞 K))⁰,
    dirichletCharCoeff 𝔪 χ 𝔞 / (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s

end NumberField

end Modulus

end NumberField
