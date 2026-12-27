/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_97_Codes

@[expose] public noncomputable section
universe u
open IsDedekindDomain
open scoped NumberField nonZeroDivisors WithZero
namespace NumberField.Modulus.NFRay
set_option backward.isDefEq.respectTransparency false
variable {K : Type u} [Field K] [NumberField K] (M : Modulus K)

open _root_.Ideal
set_option maxHeartbeats 1300000 in
lemma coprime (J : (Ideal (𝓞 K))⁰) (hj : FractionalIdeal.mk0 K J ∈ M.coprimeSubgroup) :
    IsCoprime J.val M.finitePart := by
  apply Ideal.isCoprime_iff_sup_eq.mpr
  by_contra h
  obtain ⟨P,hP,hle⟩ := Ideal.exists_le_maximal _ h
  have hm : M.finitePart ≤ P := le_sup_right.trans hle
  have hP0 : P ≠ ⊥ := fun he => M.finitePart_ne_bot (bot_unique (he ▸ hm))
  let p : HeightOneSpectrum (𝓞 K) := ⟨P,hP.isPrime,hP0⟩
  have hp : 0 < M.finiteExponent p := Nat.pos_of_ne_zero
    ((Associates.count_ne_zero_iff_dvd M.finitePart_ne_bot p.irreducible).mpr
      (Ideal.dvd_iff_le.mpr hm))
  have hz : FractionalIdeal.count K p (J.val : FractionalIdeal (𝓞 K)⁰ K) = 0 := hj p hp
  have hJ0 : J.val ≠ 0 := nonZeroDivisors.ne_zero J.property
  rw [FractionalIdeal.count_coe _ _ hJ0,Nat.cast_eq_zero] at hz
  exact ((Associates.count_ne_zero_iff_dvd hJ0 p.irreducible).mpr
    (Ideal.dvd_iff_le.mpr (le_sup_left.trans hle))) hz

set_option maxHeartbeats 1300000 in
lemma shifted (J : (Ideal (𝓞 K))⁰) (hj : FractionalIdeal.mk0 K J ∈ M.coprimeSubgroup)
    (c : (𝓞 K) ⧸ M.finitePart) :
    ∃ a : 𝓞 K, ∀ b : 𝓞 K, b ∈ J.val ∧ Ideal.Quotient.mk M.finitePart b = c ↔
      b-a ∈ J.val * M.finitePart := by
  obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective c
  have h := coprime M J hj
  have ht : t ∈ J.val ⊔ M.finitePart := h.sup_eq.symm ▸ (show t ∈ (⊤ : Ideal (𝓞 K)) from trivial)
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp ht
  refine ⟨a,fun z => ?_⟩
  rw [Ideal.mul_eq_inf_of_coprime h.sup_eq,Submodule.mem_inf,Ideal.Quotient.eq,sub_add_eq_sub_sub]
  exact and_congr (J.val.sub_mem_iff_left ha).symm (M.finitePart.sub_mem_iff_left hb)

end NumberField.Modulus.NFRay
