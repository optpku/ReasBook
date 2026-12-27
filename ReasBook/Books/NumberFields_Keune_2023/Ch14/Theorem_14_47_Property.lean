/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Norm

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

set_option maxHeartbeats 2000000 in
lemma diagonal {G C : Type u} [Group G] [Group C] [Finite G] [Finite C]
    (he : Nat.card C = Nat.card G) (z : G × C)
    (hs : ∀ c : C, ∃ g : G, (g,c) ∈ Subgroup.zpowers z)
    (g : G) (hg : (g,(1 : C)) ∈ Subgroup.zpowers z) : g = 1 := by
  let f : Subgroup.zpowers z → C := fun x => x.val.2
  have hf : Function.Surjective f := by
    intro c
    obtain ⟨a,ha⟩ := hs c
    exact ⟨⟨(a,c),ha⟩,rfl⟩
  have hc : Nat.card (Subgroup.zpowers z) ≤ Nat.card C := by
    rw [Nat.card_zpowers]
    apply Nat.le_of_dvd Nat.card_pos
    apply orderOf_dvd_iff_pow_eq_one.mpr
    ext
    · change z.1 ^ Nat.card C = 1
      rw [he]
      exact pow_card_eq_one'
    · change z.2 ^ Nat.card C = 1
      exact pow_card_eq_one'
  have hi := ((Nat.bijective_iff_surjective_and_card f).mpr
    ⟨hf,le_antisymm hc (Nat.card_le_card_of_surjective f hf)⟩).1
  exact congrArg (fun x : Subgroup.zpowers z => x.val.1)
    (hi (show f ⟨(g,1),hg⟩ = f 1 from rfl))

variable [IsAbelianGalois K L]

lemma prime_mem (m : Modulus K) (p : HeightOneSpectrum (𝓞 K))
    (hp : ¬ p.asIdeal ∣ m.finitePart) :
    HeightOneSpectrum.primeIdealUnit K p ∈ m.coprimeSubgroup := by
  intro q hq
  have hn : p ≠ q := fun h => hp (h.symm ▸ (finiteExponent_pos_iff_dvd m q).mp hq)
  exact FractionalIdeal.count_maximal_coprime K q hn

set_option maxHeartbeats 2000000 in
lemma from_primes (m : Modulus K) (hm : ContainsRamifiedPrimes m L)
    (he : Nat.card (m.RelativeRayClassGroup L) = Module.finrank K L)
    (z : Gal(L/K) × m.RelativeRayClassGroup L)
    (h : ∀ (p : HeightOneSpectrum (𝓞 K)) (hp : ¬ p.asIdeal ∣ m.finitePart),
      (full K L (HeightOneSpectrum.primeIdealUnit K p),
        QuotientGroup.mk' (m.relativeRaySubgroup L) ⟨_, prime_mem m p hp⟩) ∈ Subgroup.zpowers z) :
    m.IsArtinMapFor L (full K L) := by
  let c := QuotientGroup.mk' (m.relativeRaySubgroup L)
  let f := ((full K L).comp m.coprimeSubgroup.subtype).prod c
  have hall (I : m.coprimeSubgroup) : f I ∈ Subgroup.zpowers z := by
    let H := ((Subgroup.zpowers z).comap f).map m.coprimeSubgroup.subtype
    have hi : I.val ∈ H := by
      apply fractionalIdeal_mem_of_prime_factors
      intro p hp
      have hd : ¬ p.asIdeal ∣ m.finitePart := fun hd =>
        hp (I.property p ((finiteExponent_pos_iff_dvd m p).mpr hd))
      exact ⟨⟨_,prime_mem m p hd⟩,h p hd,rfl⟩
    obtain ⟨a,ha,ha'⟩ := hi
    exact (show a = I from Subtype.ext ha') ▸ (show f a ∈ Subgroup.zpowers z from ha)
  letI : Finite (m.RelativeRayClassGroup L) := (relative_card_bound m L).1
  have hs (b : m.RelativeRayClassGroup L) : ∃ σ : Gal(L/K), (σ,b) ∈ Subgroup.zpowers z := by
    obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (m.relativeRaySubgroup L) b
    exact ⟨_,hall a⟩
  apply full_artin m hm
  rintro _ ⟨α,hα,rfl⟩
  let a : m.coprimeSubgroup := ⟨toPrincipalIdeal (𝓞 K) K α,oneModSubgroup_le_primeToSubgroup m hα⟩
  have hr : a ∈ m.raySubgroup.subgroupOf m.coprimeSubgroup := ⟨α,hα,rfl⟩
  have hc : c a = 1 := (QuotientGroup.eq_one_iff (N := m.relativeRaySubgroup L) a).mpr
    ((show m.raySubgroup.subgroupOf m.coprimeSubgroup ≤ m.relativeRaySubgroup L from le_sup_right) hr)
  have hh : (full K L a.val,c a) ∈ Subgroup.zpowers z := hall a
  rw [hc] at hh
  exact diagonal (he.trans (IsGalois.card_aut_eq_finrank K L).symm) z hs _ hh
end NumberField.NFReciprocity
