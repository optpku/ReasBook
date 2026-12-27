/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Principal
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

set_option maxHeartbeats 1300000 in
lemma finite_ray : Finite M.RayClassGroup := by
  letI : Finite ((𝓞 K) ⧸ M.finitePart) :=
    Ring.HasFiniteQuotients.finiteQuotient M.finitePart_ne_bot
  choose a x hx hc he using represent M
  let f := fun C : (ordinary M).ker => (Ideal.Quotient.mk M.finitePart (a C), signs (a C))
  have hi : Function.Injective f := by
    intro A B h
    have hr := congruent M (hx A) (hx B) (hc B) (congrArg Prod.fst h) (congrArg Prod.snd h)
    apply Subtype.ext
    rw [← he A,← he B,← div_eq_one,← map_div]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨_,hr,map_div (toPrincipalIdeal (𝓞 K) K) _ _⟩
  letI : Fintype (ordinary M).ker := @Fintype.ofFinite _ (Finite.of_injective f hi)
  letI : Fintype ((FractionalIdeal (𝓞 K)⁰ K)ˣ ⧸ (toPrincipalIdeal (𝓞 K) K).range) :=
    Fintype.ofEquiv (ClassGroup (𝓞 K)) (ClassGroup.equiv K).toEquiv
  letI := Group.fintypeOfKerOfCodom (ordinary M)
  infer_instance

end NumberField.Modulus.NFRay
