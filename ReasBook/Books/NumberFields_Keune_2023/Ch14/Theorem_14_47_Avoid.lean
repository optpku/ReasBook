/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_47_Equality
public import NumberFields_Keune_2023.Ch13.Proposition_13_35
public import NumberFields_Keune_2023.Ch13.Lemma_13_40

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open NFHasse
set_option maxHeartbeats 2000000 in
open scoped Classical in
lemma avoid_classes (f : (FractionalIdeal (𝓞 L)⁰ L)ˣ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (m : Modulus K) (n : Modulus L)
    (h : ∀ I ∈ n.coprimeSubgroup, f I ∈ m.coprimeSubgroup) :
    ∃ t : Finset (HeightOneSpectrum (𝓞 K)), (∀ p ∈ t, ¬ 0 < m.finiteExponent p) ∧
      ∀ s, t ⊆ s →
      ∀ I, ∃ y : Lˣ, outside s (f I) = outside s (f (toPrincipalIdeal (𝓞 L) L y)) := by
  let H := (toPrincipalIdeal (𝓞 L) L).range
  let M := (FractionalIdeal (𝓞 L)⁰ L)ˣ ⧸ H
  let q := QuotientGroup.mk' H
  let e : ClassGroup (𝓞 L) ≃* M := ClassGroup.equiv L
  letI : Fintype M := Fintype.ofEquiv _ e.toEquiv
  have rep (c : M) : ∃ I ∈ n.coprimeSubgroup, q I = c := by
    obtain ⟨J,rfl⟩ := QuotientGroup.mk'_surjective H c
    have hJ : J ∈ (⊥ : Modulus L).coprimeSubgroup := by
      intro p hp
      have hd : p.asIdeal ∣ (⊤ : Ideal (𝓞 L)) := (finiteExponent_pos_iff_dvd _ _).mp hp
      exact (p.isPrime.ne_top (top_unique (Ideal.dvd_iff_le.mp hd))).elim
    obtain ⟨b,_,hb⟩ := exists_oneMod_mul_toPrincipalIdeal_mem_coprimeSubgroup
      (show (⊥ : Modulus L) ≤ n from bot_le) ⟨J,hJ⟩
    refine ⟨_,hb,?_⟩
    have hh : q (toPrincipalIdeal (𝓞 L) L b) = 1 :=
      (QuotientGroup.eq_one_iff _).mpr ⟨b,rfl⟩
    rw [map_mul,hh,mul_one]
  choose r hr' hr using rep
  let g (c : M) := (FractionalIdeal.countEquiv K (f (r c))).toAdd.support
  refine ⟨Finset.univ.biUnion g,?_,?_⟩
  · intro p hp hpos
    obtain ⟨c,_,hc⟩ := Finset.mem_biUnion.mp hp
    apply (Finsupp.mem_support_iff.mp hc)
    rw [FractionalIdeal.countEquiv_apply]
    exact h _ (hr' c) p hpos
  intro s hs I
  have ht : outside s (f (r (q I))) = 1 :=
    (discarded _ s).mpr (fun p hp => hs (Finset.mem_biUnion.mpr ⟨q I,Finset.mem_univ _,hp⟩))
  have hx : I / r (q I) ∈ H := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (I / r (q I)) = 1
    rw [map_div,show q (r (q I)) = q I from hr _,div_self']
  obtain ⟨y,hy⟩ := hx
  refine ⟨y,?_⟩
  rw [hy,map_div,map_div,ht,div_one]

set_option maxHeartbeats 2000000 in
lemma meet {m n : Modulus K} [IsAbelianGalois K L]
    (hm : m.IsArtinMapFor L (full K L)) (hn : n.IsArtinMapFor L (full K L)) :
    (m ⊓ n).IsArtinMapFor L (full K L) := by
  apply full_artin
  · intro p hp
    rw [finitePart_inf,Ideal.dvd_iff_le]
    exact sup_le (Ideal.dvd_iff_le.mp (hm.1.1 p hp)) (Ideal.dvd_iff_le.mp (hn.1.1 p hp))
  · rintro _ ⟨a,ha,rfl⟩
    change a ∈ (m ⊓ n).oneModSubgroup at ha
    rw [oneMod_inf_eq_sup] at ha
    obtain ⟨b,hb,c,hc,rfl⟩ := Subgroup.mem_sup.mp ha
    rw [map_mul]
    exact (full K L).ker.mul_mem (hm.1.2 ⟨b,hb,rfl⟩) (hn.1.2 ⟨c,hc,rfl⟩)
end NumberField.NFReciprocity
