/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Definition_20_2

@[expose] public section

open scoped NumberField RestrictedProduct Valued
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

theorem isOpen_SAdeleRingBase (K : Type u) [Field K] [NumberField K]
    (S : Set (HeightOneSpectrum (𝓞 K))) :
    IsOpen (SAdeleRingBase K S : Set (AdeleRing (𝓞 K) K)) := by
  have hopen (q : HeightOneSpectrum (𝓞 K)) :
      IsOpen (q.adicCompletionIntegers K : Set (q.adicCompletion K)) :=
    Valued.isOpen_integer _
  have h := RestrictedProduct.isOpen_forall_imp_mem
    (R := fun q : HeightOneSpectrum (𝓞 K) ↦ q.adicCompletion K)
    (A := fun q ↦ (q.adicCompletionIntegers K : Set (q.adicCompletion K)))
    hopen (p := fun q ↦ q ∉ S)
  exact h.preimage (continuous_snd : Continuous
    (Prod.snd : AdeleRing (𝓞 K) K → FiniteAdeleRing (𝓞 K) K))

end NumberField
