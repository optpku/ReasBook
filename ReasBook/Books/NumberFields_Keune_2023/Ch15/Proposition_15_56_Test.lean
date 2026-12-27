/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Characters
public import NumberFields_Keune_2023.Ch15.Proposition_15_56_Cyclic

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFSplit
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFHasse NFChange NFExist NFReciprocity
variable {n : ℕ}

open scoped Classical in
lemma coprime_divisor (d : Modulus K) (s : Finset (HeightOneSpectrum (𝓞 K)))
    (hd : ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ d.finitePart → p ∈ s)
    (a : Kˣ) : divisor s a ∈ d.coprimeSubgroup := by
  intro p hp
  rw [divisor,MonoidHom.comp_apply,outside_count,if_neg (not_not.mpr
    (hd p ((finiteExponent_pos_iff_dvd d p).mp hp)))]

set_option maxHeartbeats 1800000 in
lemma local_test (hn : 1 < n) (hζ : (primitiveRoots n K).Nonempty)
    (s : Finset (HeightOneSpectrum (𝓞 K))) (m : Modulus K) (hm : m.infinitePart = Set.univ)
    (R : Set (HeightOneSpectrum (𝓞 K))) (V : Set (InfinitePlace K))
    (d : Modulus K) (ψ : DirichletChar K d)
    (hd : ∀ p : HeightOneSpectrum (𝓞 K), p.asIdeal ∣ d.finitePart → p ∈ s)
    (hp : ∀ p ∈ R, ψ.IsTrivialAtPrime p.asIdeal)
    (hv : ∀ v ∈ V, v ∉ d.infinitePart)
    (f : Kˣ →* ℂˣ) (hf : ∀ x, f x ^ n = 1)
    (he : ∀ (b : Kˣ) (J : d.coprimeSubgroup), divisor s b = J.val → f b = ψ (RayClassGroup.mk d J))
    (a : Kˣ) (ha : a ∈ side s n m Rᶜ Vᶜ) : f a = 1 := by
  obtain ⟨y,b,rfl,hb,hb'⟩ := adjust s n m Rᶜ Vᶜ hn hζ hm d
    (fun p h => ⟨hd p h,fun hr => free ψ p (hp p hr) h⟩)
    (fun v h _ hr => hv v hr h) a ha
  rw [map_mul,map_pow,hf,one_mul]
  let H := (DirichletChar.coprimeIdealHom ψ).ker.map d.coprimeSubgroup.subtype
  have hh : divisor s b ∈ H := by
    change outside s (toPrincipalIdeal (𝓞 K) K b) ∈ H
    apply strip
    · let I : d.coprimeSubgroup := ⟨_,oneModSubgroup_le_primeToSubgroup d hb⟩
      have hi : RayClassGroup.mk d I = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨b,hb,rfl⟩
      exact ⟨I,show ψ (RayClassGroup.mk d I) = 1 by rw [hi,map_one],rfl⟩
    · intro p hp' h
      obtain ⟨I,hI,hi⟩ := hp p (Classical.byContradiction (fun h' => h (hb' p hp' h')))
      exact ⟨I,hi,Units.ext hI⟩
  obtain ⟨J,hJ,heq⟩ := hh
  exact (he b J heq.symm).trans hJ

end NumberField.NFSplit
