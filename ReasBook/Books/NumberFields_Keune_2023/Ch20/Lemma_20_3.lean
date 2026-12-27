/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Lemma_20_9

/-! # Lemma 20.2 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

/-- The ring of S-adèles, with its product topology, is locally compact. -/
theorem locallyCompactSpace_sAdeleRing (S : Finset (HeightOneSpectrum (𝓞 K))) :
    LocallyCompactSpace (SAdeleRingBase K (S : Set (HeightOneSpectrum (𝓞 K)))) := by
  haveI := locallyCompactSpace_adeleRing K
  have h : IsClosed (SAdeleRingBase K (S : Set _) : Set (AdeleRing (𝓞 K) K)) := by
    change IsClosed {x : AdeleRing (𝓞 K) K | ∀ q ∉ S, x.2 q ∈ q.adicCompletionIntegers K}
    simp only [Set.setOf_forall]
    apply isClosed_iInter
    intro q
    apply isClosed_iInter
    intro _
    have ev : Continuous (fun x : FiniteAdeleRing (𝓞 K) K => x q) :=
      RestrictedProduct.continuous_eval q
    exact (Valued.isClosed_valuationSubring _).preimage (ev.comp continuous_snd)
  exact h.locallyCompactSpace

end NumberField
