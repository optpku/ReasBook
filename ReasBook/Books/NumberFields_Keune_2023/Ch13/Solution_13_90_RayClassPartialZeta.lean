/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53_DirichletCharacter
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K]

namespace Modulus

section NumberField

variable [NumberField K]

noncomputable def idealClass (𝔪 : Modulus K) (𝔞 : (Ideal (𝓞 K))⁰)
    (h : FractionalIdeal.mk0 K 𝔞 ∈ 𝔪.coprimeSubgroup) : 𝔪.RayClassGroup :=
  RayClassGroup.mk 𝔪 ⟨FractionalIdeal.mk0 K 𝔞, h⟩

open scoped Classical in

noncomputable def partialZeta (𝔪 : Modulus K) (C : 𝔪.RayClassGroup) (s : ℂ) : ℂ :=
  ∑' 𝔞 : (Ideal (𝓞 K))⁰,
    (if h : FractionalIdeal.mk0 K 𝔞 ∈ 𝔪.coprimeSubgroup then
        (if idealClass 𝔪 𝔞 h = C then (1 : ℂ) else 0)
      else 0) /
      (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s

open scoped Classical in

noncomputable def coprimeIdealZeta (𝔪 : Modulus K) (s : ℂ) : ℂ :=
  ∑' 𝔞 : (Ideal (𝓞 K))⁰,
    (if FractionalIdeal.mk0 K 𝔞 ∈ 𝔪.coprimeSubgroup then (1 : ℂ) else 0) /
      (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s

end NumberField

end Modulus

end NumberField
