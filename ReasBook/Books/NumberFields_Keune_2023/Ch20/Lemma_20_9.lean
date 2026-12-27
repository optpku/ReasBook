/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Definition_20_2
public import NumberFields_Keune_2023.Ch17.AdicCompletionLocalField

/-! # Lemma 20.5 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField WithZero RestrictedProduct nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable (K : Type u) [Field K] [NumberField K]

/-- The topological ring of adèles of a number field is locally compact. -/
theorem locallyCompactSpace_adeleRing : LocallyCompactSpace (AdeleRing (𝓞 K) K) := by
  letI (q : HeightOneSpectrum (𝓞 K)) : CompactSpace (q.adicCompletionIntegers K) :=
    (Valued.integer.compactSpace_iff_completeSpace_and_isDiscreteValuationRing_and_finite_residueField
      (K := q.adicCompletion K) (Γ₀ := ℤᵐ⁰)).mpr
        ⟨(Valued.isClosed_valuationSubring _).isComplete.completeSpace_coe,
          inferInstanceAs (IsDiscreteValuationRing (q.adicCompletionIntegers K)),
          Ramification.finite_adicCompletion_residueField q⟩
  letI : Fact (∀ q : HeightOneSpectrum (𝓞 K),
    IsOpen (q.adicCompletionIntegers K : Set (q.adicCompletion K))) :=
    ⟨fun q => Valued.isOpen_valuationSubring _⟩
  letI (q : HeightOneSpectrum (𝓞 K)) : LocallyCompactSpace (q.adicCompletion K) :=
    letI : ValuativeRel (q.adicCompletion K) := ValuativeRel.ofValuation
      (Valued.v : Valuation (q.adicCompletion K) ℤᵐ⁰)
    letI := Ramification.adicCompletion_isNonarchimedeanLocalField q
    inferInstance
  haveI : WeaklyLocallyCompactSpace (FiniteAdeleRing (𝓞 K) K) := by
    unfold FiniteAdeleRing
    exact RestrictedProduct.weaklyLocallyCompactSpace_of_cofinite (fun q => Valued.isOpen_valuationSubring _)
      (.of_forall (fun q => isCompact_iff_compactSpace.mpr (inferInstanceAs (CompactSpace (q.adicCompletionIntegers K)))))
  letI : LocallyCompactSpace (FiniteAdeleRing (𝓞 K) K) := inferInstance
  exact inferInstanceAs (LocallyCompactSpace (InfiniteAdeleRing K × FiniteAdeleRing (𝓞 K) K))

end NumberField
