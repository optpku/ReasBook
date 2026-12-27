/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.AdeleRing
public import Mathlib.NumberTheory.NumberField.Completion.LiesOverInstances
public import Mathlib.RingTheory.DedekindDomain.AdicValuation

@[expose] public section

open scoped NumberField
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

/-- `𝔸^S(L)`, the subring of `S`-adèles of a finite extension `L : K`: the adèles of `L` whose
component at every finite prime `𝔮` of `L` above a prime `𝔭 ∉ S` of `K` is integral, i.e. lies in
the local ring of integers `O_𝔮 = q.adicCompletionIntegers L`. -/
def SAdeleRing (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (S : Set (HeightOneSpectrum (𝓞 K))) :
    Subring (AdeleRing (𝓞 L) L) where
  carrier := {x | ∀ (p : HeightOneSpectrum (𝓞 K)), p ∉ S →
    ∀ (q : HeightOneSpectrum (𝓞 L)), q.asIdeal.LiesOver p.asIdeal →
      x.2 q ∈ q.adicCompletionIntegers L}
  zero_mem' := fun _ _ _ _ => zero_mem _
  add_mem' := fun ha hb p hp q hq => add_mem (ha p hp q hq) (hb p hp q hq)
  neg_mem' := fun ha p hp q hq => neg_mem (ha p hp q hq)
  one_mem' := fun _ _ _ _ => one_mem _
  mul_mem' := fun ha hb p hp q hq => mul_mem (ha p hp q hq) (hb p hp q hq)

/-- Membership in the subring `𝔸^S(L)` of `S`-adèles: an adèle of `L` lies in `𝔸^S(L)` exactly
when its component at every finite prime `𝔮` of `L` above a prime `𝔭` of `K` with `𝔭 ∉ S` belongs to `O_𝔮`. -/
lemma mem_SAdeleRing_iff (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] (S : Set (HeightOneSpectrum (𝓞 K)))
    {x : AdeleRing (𝓞 L) L} :
    x ∈ SAdeleRing K L S ↔ ∀ (p : HeightOneSpectrum (𝓞 K)), p ∉ S →
      ∀ (q : HeightOneSpectrum (𝓞 L)), q.asIdeal.LiesOver p.asIdeal →
        x.2 q ∈ q.adicCompletionIntegers L := Iff.rfl

lemma SAdeleRing_mono (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [FiniteDimensional K L] {S T : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ T) :
    SAdeleRing K L S ≤ SAdeleRing K L T := fun _ hx p hp q hq => hx p (fun hs => hp (h hs)) q hq

end NumberField
