/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Exercise_17_122_Discriminant
public import NumberFields_Keune_2023.Ch6.Corollary_6_42_Factorization
public import NumberFields_Keune_2023.Ch6.Exercise_6_67_Localization
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

noncomputable section

open Ideal

namespace IsDedekindDomain

universe u v w

variable {R : Type u} {K : Type v} {L : Type w}

section Instances

variable [CommRing R] [IsDedekindDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]

instance isFractionRing_localizationAt (v : HeightOneSpectrum R) :
    IsFractionRing (localizationAt {v} K) K :=
  inferInstance

/-- Integrality at a single prime is the localization at the complement of that prime. -/
theorem isLocalization_localizationAt_singleton (v : HeightOneSpectrum R) :
    IsLocalization v.asIdeal.primeCompl (localizationAt {v} K) := by
  have h : localizationAt {v} K =
      Localization.subalgebra.ofField K v.asIdeal.primeCompl v.asIdeal.primeCompl_le_nonZeroDivisors := by
    ext x
    change (∀ p ∉ ({v} : Set (HeightOneSpectrum R))ᶜ, p.valuation K x ≤ 1) ↔
      x ∈ v.valuationSubringAtPrime K
    rw [v.valuationSubringAtPrime_eq_valuationSubring]
    exact ⟨fun h ↦ h v (by simp), fun h p hp ↦ by
      have he : p = v := by simpa using hp
      subst p
      exact h⟩
  rw [h]
  infer_instance

/-- A prime localization of an integrally closed Dedekind domain is integrally closed. -/
instance isIntegrallyClosed_localizationAt (v : HeightOneSpectrum R) :
    IsIntegrallyClosed (localizationAt {v} K) :=
  haveI := isLocalization_localizationAt_singleton (K := K) v
  isIntegrallyClosed_of_isLocalization (S := ↥(localizationAt {v} K))
    (M := v.asIdeal.primeCompl) v.asIdeal.primeCompl_le_nonZeroDivisors

end Instances

variable [CommRing R] [IsDedekindDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

noncomputable def discriminantLocalFactor (v : HeightOneSpectrum R) : Ideal R :=
  (Ideal.discriminant (localizationAt {v} K) K L).under R

omit [Algebra R L] [IsScalarTower R K L] [Algebra.IsSeparable K L] in
/-- Defining equation of `IsDedekindDomain.discriminantLocalFactor`: the local factor
`𝔡_{R_𝔭}(L) ∩ R` is the `Ideal.comap` of the local discriminant `𝔡_{R_𝔭}(L)` along the structure
map `R ⟶ ↥R_𝔭`, i.e. mathlib's `Ideal.under` spelling. -/
theorem discriminantLocalFactor_def (v : HeightOneSpectrum R) :
    discriminantLocalFactor (K := K) (L := L) v =
      Ideal.comap (algebraMap R (localizationAt {v} K))
        (Ideal.discriminant (localizationAt {v} K) K L) :=
  rfl

noncomputable def discriminantLocalFactorProd : Ideal R :=
  ∏ᶠ v : HeightOneSpectrum R, discriminantLocalFactor (K := K) (L := L) v

end IsDedekindDomain
