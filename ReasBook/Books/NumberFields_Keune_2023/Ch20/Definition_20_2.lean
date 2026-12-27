/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

open scoped NumberField
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

def SAdeleRingBase (K : Type u) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) : Subring (AdeleRing (𝓞 K) K) where
  carrier := {x | ∀ q ∉ S, x.2 q ∈ q.adicCompletionIntegers K}
  zero_mem' := fun _ _ ↦ zero_mem _
  add_mem' := fun hx hy q hq ↦ add_mem (hx q hq) (hy q hq)
  neg_mem' := fun hx q hq ↦ neg_mem (hx q hq)
  one_mem' := fun _ _ ↦ one_mem _
  mul_mem' := fun hx hy q hq ↦ mul_mem (hx q hq) (hy q hq)

/-- Membership in the ring of `S`-adèles `𝔸^S(K)`: an adèle of `K` lies in `𝔸^S(K)` exactly when
its component at every finite prime `𝔭` of `K` outside `S` lies in `O_𝔭`, i.e. is integral. -/
lemma mem_SAdeleRingBase_iff (K : Type u) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) {x : AdeleRing (𝓞 K) K} :
    x ∈ SAdeleRingBase K S ↔ ∀ q ∉ S, x.2 q ∈ q.adicCompletionIntegers K := Iff.rfl

lemma SAdeleRingBase_mono (K : Type u) [Field K] [NumberField K]
    {S T : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) :
    SAdeleRingBase K S ≤ SAdeleRingBase K T :=
  fun _ hx q hq ↦ hx q (fun hqS ↦ hq (h hqS))

lemma SAdeleRingBase_empty (K : Type u) [Field K] [NumberField K] {x : AdeleRing (𝓞 K) K} :
    x ∈ SAdeleRingBase K (∅ : Set (HeightOneSpectrum (𝓞 K))) ↔
      ∀ q, x.2 q ∈ q.adicCompletionIntegers K := by
  simp [mem_SAdeleRingBase_iff]

end NumberField
