/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53_DirichletCharacter
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.ClassGroup.Basic

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

def IsIdealCharacter (χ : (Ideal (𝓞 K))⁰ → ℂ) : Prop :=
  (∀ 𝔞 𝔟, χ (𝔞 * 𝔟) = χ 𝔞 * χ 𝔟) ∧ ∀ 𝔞, ‖χ 𝔞‖ = 1 ∨ χ 𝔞 = 0

namespace Modulus

open scoped Classical in

noncomputable def DirichletChar.idealValue {𝔪 : Modulus K} (χ : DirichletChar K 𝔪)
    (𝔞 : (Ideal (𝓞 K))⁰) : ℂ :=
  if h : FractionalIdeal.mk0 K 𝔞 ∈ 𝔪.coprimeSubgroup then
    (χ (RayClassGroup.mk 𝔪 ⟨FractionalIdeal.mk0 K 𝔞, h⟩) : ℂ)
  else 0

end Modulus

end NumberField
