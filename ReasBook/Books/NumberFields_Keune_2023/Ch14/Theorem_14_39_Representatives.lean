/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Theorem_14_39_RayBound
public import Mathlib.NumberTheory.NumberField.ClassNumber

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors
open IsDedekindDomain
namespace NumberField.NFHasse
open Modulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma discarded (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) (s : Finset (HeightOneSpectrum (𝓞 K))) :
    outside s I = 1 ↔ (FractionalIdeal.countEquiv K I).toAdd.support ⊆ s := by
  constructor
  · intro h p hp
    by_contra hn
    have he := congrArg (fun J => (FractionalIdeal.countEquiv K J).toAdd p) h
    rw [FractionalIdeal.countEquiv_apply, outside_count, if_pos hn, map_one] at he
    exact (Finsupp.mem_support_iff.mp hp) he
  · intro h
    apply (FractionalIdeal.countEquiv K).injective
    apply Multiplicative.toAdd.injective
    ext p
    rw [FractionalIdeal.countEquiv_apply, outside_count,map_one]
    change (if p ∉ s then FractionalIdeal.count K p I else 0) = 0
    by_cases hp : p ∈ s
    · rw [if_neg (not_not.mpr hp)]
    · rw [if_pos hp]
      by_contra hn
      exact hp (h (Finsupp.mem_support_iff.mpr hn))

set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma clear_classes (f : (FractionalIdeal (𝓞 L)⁰ L)ˣ →* (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ t : Finset (HeightOneSpectrum (𝓞 K)), ∀ s, t ⊆ s →
      ∀ I, ∃ y : Lˣ, outside s (f I) = outside s (f (toPrincipalIdeal (𝓞 L) L y)) := by
  let H := (toPrincipalIdeal (𝓞 L) L).range
  let M := (FractionalIdeal (𝓞 L)⁰ L)ˣ ⧸ H
  let q := QuotientGroup.mk' H
  let e : ClassGroup (𝓞 L) ≃* M := ClassGroup.equiv L
  letI : Fintype M := Fintype.ofEquiv _ e.toEquiv
  choose r hr using QuotientGroup.mk'_surjective H
  let g (c : M) := (FractionalIdeal.countEquiv K (f (r c))).toAdd.support
  refine ⟨Finset.univ.biUnion g,?_⟩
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

variable [Algebra K L] [FiniteDimensional K L]
set_option maxHeartbeats 1600000 in
open scoped Classical in
lemma choose_support (a : Kˣ) (r : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ s : Finset (HeightOneSpectrum (𝓞 K)), r ⊆ s ∧ a ∈ (divisor s).ker ∧
      (∀ I : (FractionalIdeal (𝓞 K)⁰ K)ˣ, ∃ b : Kˣ, outside s I = divisor s b) ∧
      (∀ m : Modulus K, (∀ p, 0 < m.finiteExponent p ↔ p ∈ s) →
        (m.normUnitsOneModSubgroup L ⊔ (divisor s).ker).index ≤ Module.finrank K L) := by
  obtain ⟨u,hu⟩ := clear_classes (MonoidHom.id (FractionalIdeal (𝓞 K)⁰ K)ˣ)
  obtain ⟨v,hv⟩ := clear_classes (relNorm K L)
  let t := (FractionalIdeal.countEquiv K (toPrincipalIdeal (𝓞 K) K a)).toAdd.support
  let s := r ∪ t ∪ u ∪ v
  have ht : t ⊆ s := by intro p hp;simp [s,hp]
  have hsu : u ⊆ s := by intro p hp;simp [s,hp]
  have hsv : v ⊆ s := by intro p hp;simp [s,hp]
  refine ⟨s,by intro p hp;simp [s,hp],(discarded _ s).mpr ht,hu s hsu,?_⟩
  intro m hm
  apply ray_bound m s hm
  intro J
  obtain ⟨y,hy⟩ := hv s hsv J
  rw [relNorm_toPrincipalIdeal] at hy
  exact ⟨y,hy⟩
end NumberField.NFHasse
