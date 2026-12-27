/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

import all NumberFields_Keune_2023.Ch10.Definition_10_56_Primes
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import NumberFields_Keune_2023.Ch15.Definition_15_30

@[expose] public section

noncomputable section

universe u

open IsDedekindDomain

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

/-- The finite primes contained in a collection `S` of primes of `K`: the set of
`𝔭 : HeightOneSpectrum (𝓞 K)` whose associated finite place `FinitePlace.mk (K := K) 𝔭` lies in
`S`. This is the part of `S` that gives a subgroup `K^S` of `Kˣ`. -/
def finitePrimePart (S : Set (NumberField.Prime K)) : Set (HeightOneSpectrum (𝓞 K)) :=
  {𝔭 | NumberField.Prime.finite K (FinitePlace.mk (K := K) 𝔭) ∈ S}

/-- Membership in `NumberField.finitePrimePart`: a finite prime `𝔭` belongs to the finite part of
`S` exactly when its associated place `FinitePlace.mk (K := K) 𝔭` lies in `S`. -/
theorem finitePrimePart_mem_iff (S : Set (NumberField.Prime K))
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    𝔭 ∈ finitePrimePart K S ↔ NumberField.Prime.finite K (FinitePlace.mk (K := K) 𝔭) ∈ S :=
  Iff.rfl

/-- A finite collection of primes of `K` has only finitely many finite primes. -/
theorem finitePrimePart_finite (S : Set (NumberField.Prime K)) (hS : S.Finite) :
    (finitePrimePart K S).Finite := by
  let f : HeightOneSpectrum (𝓞 K) → Prime K := fun p => Prime.finite K (FinitePlace.mk p)
  have hi : Function.Injective f :=
    Sum.inl_injective.comp (FinitePlace.equivHeightOneSpectrum (K := K)).symm.injective
  exact hS.preimage hi.injOn

theorem finitePrimePart_ncard_add_infinitePlaces (S : Set (NumberField.Prime K))
    (hSfin : S.Finite) (hS : IsSaturated K S) :
    Nat.card S = (finitePrimePart K S).ncard + Fintype.card (InfinitePlace K) := by
  let e := FinitePlace.equivHeightOneSpectrum (K := K)
  let f : (finitePrimePart K S ⊕ InfinitePlace K) → S :=
    Sum.elim (fun p => ⟨Sum.inl (e.symm p.val),p.property⟩)
      (fun v => ⟨Sum.inr v,hS ⟨v,Set.mem_univ _,rfl⟩⟩)
  have hi : Function.Injective f := by
    intro a b hab
    have h := congrArg Subtype.val hab
    cases a <;> cases b
    · exact congrArg Sum.inl (Subtype.ext (e.symm.injective (Sum.inl.inj h)))
    · simp [f] at h
    · simp [f] at h
    · exact congrArg Sum.inr (Sum.inr.inj h)
  have hs : Function.Surjective f := by
    rintro ⟨p,hp⟩
    cases p with
    | inl v =>
      have he : e v ∈ finitePrimePart K S := by
        change Sum.inl (e.symm (e v)) ∈ S
        rwa [e.symm_apply_apply]
      exact ⟨Sum.inl ⟨e v,he⟩,Subtype.ext (congrArg Sum.inl (e.symm_apply_apply v))⟩
    | inr v => exact ⟨Sum.inr v,rfl⟩
  letI := (finitePrimePart_finite K S hSfin).to_subtype
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩),Nat.card_sum,
      Nat.card_coe_set_eq (finitePrimePart K S),Nat.card_eq_fintype_card (α := InfinitePlace K)]

end NumberField
