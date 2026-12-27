/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Corollary_17_63_Factor
public import NumberFields_Keune_2023.Ch17.Proposition_17_62
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Corollary 17.25 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberFieldText.Ch17
open IsDedekindDomain

theorem different_eq_finprod_contracted_local_differents
    {R S K L : Type*} [CommRing R] [IsDedekindDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [CommRing S] [IsDedekindDomain S] [Algebra R S] [Algebra S L]
    [IsScalarTower R S L] [IsIntegralClosure S R L] [IsFractionRing S L]
    [Module.IsTorsionFree R S]

    (p : HeightOneSpectrum S → HeightOneSpectrum R)
    (hp : ∀ q, (p q).asIdeal = q.asIdeal.under R)
    (localAlgebra : ∀ q, Algebra ((p q).adicCompletionIntegers K) (q.adicCompletionIntegers L))
    (baseClosed : ∀ q, IsIntegrallyClosed ((p q).adicCompletionIntegers K))
    (localDedekind : ∀ q, IsDedekindDomain (q.adicCompletionIntegers L))
    (localTorsionFree : ∀ q, letI := localAlgebra q
      Module.IsTorsionFree ((p q).adicCompletionIntegers K) (q.adicCompletionIntegers L))
    (baseAlgebra : ∀ q, Algebra R (q.adicCompletionIntegers L))
    (towerLocal : ∀ q, letI := localAlgebra q
      letI := baseAlgebra q
      IsScalarTower R ((p q).adicCompletionIntegers K) (q.adicCompletionIntegers L))
    (towerGlobal : ∀ q, letI := baseAlgebra q
      IsScalarTower R S (q.adicCompletionIntegers L)) :
    let localFactor (q : HeightOneSpectrum S) : Ideal S :=
      letI := localAlgebra q
      letI := baseClosed q
      letI := localDedekind q
      letI := localTorsionFree q
      (differentIdeal ((p q).adicCompletionIntegers K) (q.adicCompletionIntegers L)).comap
        (algebraMap S (q.adicCompletionIntegers L))
    Set.Finite {q | localFactor q ≠ 1} ∧ differentIdeal R S = ∏ᶠ q, localFactor q := by
  let localFactor (q : HeightOneSpectrum S) : Ideal S :=
    letI := localAlgebra q
    letI := baseClosed q
    letI := localDedekind q
    letI := localTorsionFree q
    (differentIdeal ((p q).adicCompletionIntegers K) (q.adicCompletionIntegers L)).comap
      (algebraMap S (q.adicCompletionIntegers L))
  letI : Algebra.IsIntegral R S := IsIntegralClosure.isIntegral_algebra R L
  letI : Module.Finite R S := IsIntegralClosure.finite R K L S
  have hD : differentIdeal R S ≠ 0 := by
    change differentIdeal R S ≠ ⊥
    rw [ne_eq,← FractionalIdeal.coeIdeal_inj (K:=L),coeIdeal_differentIdeal (K:=K)]
    simp
  have h : localFactor = fun q : HeightOneSpectrum S => q.maxPowDividing (differentIdeal R S) := by
    funext q
    letI := localAlgebra q
    letI := baseClosed q
    letI := localDedekind q
    letI := localTorsionFree q
    letI := baseAlgebra q
    letI := towerLocal q
    letI := towerGlobal q
    letI : q.asIdeal.LiesOver (p q).asIdeal := ⟨hp q⟩
    have he := different_completion_eq_extension (K:=K) (L:=L) (p q) q
    change (differentIdeal ((p q).adicCompletionIntegers K) (q.adicCompletionIntegers L)).comap
      (algebraMap S (q.adicCompletionIntegers L)) = _
    rw [he]
    exact Contraction.contracted_factor L q _ hD
  change Set.Finite {q | localFactor q ≠ 1} ∧ differentIdeal R S = ∏ᶠ q, localFactor q
  rw [h]
  exact ⟨Ideal.hasFiniteMulSupport hD,(Ideal.finprod_heightOneSpectrum_factorization hD).symm⟩

end NumberFieldText.Ch17
