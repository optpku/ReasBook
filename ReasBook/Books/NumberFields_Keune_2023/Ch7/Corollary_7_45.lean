/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Corollary_7_45_Localization
public import NumberFields_Keune_2023.Ch7.Proposition_7_43
public import NumberFields_Keune_2023.Ch6.Corollary_6_42

/-! # Corollary 7.24 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open Ideal

namespace IsDedekindDomain

universe u v w

variable {R : Type u} {K : Type v} {L : Type w}
variable [CommRing R] [IsDedekindDomain R]
variable [Field K] [Algebra R K] [IsFractionRing R K]
variable [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L]
variable [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem discriminantLocalFactor_eq_maxPowDividing (v : HeightOneSpectrum R) :
    discriminantLocalFactor (K := K) (L := L) v =
      v.maxPowDividing (discriminant R K L) :=
  by
    let S := localizationAt {v} K
    letI : IsLocalization v.asIdeal.primeCompl S := isLocalization_localizationAt_singleton v
    rw [discriminantLocalFactor_def, ← Ideal.discriminant_localization_of_dedekind v.asIdeal]
    rw [comap_map_localizationAt_eq_maxPowDividingProd {v}]
    · simp [maxPowDividingProd]
    · exact Ideal.discriminant_ne_bot R K L

theorem discriminant_eq_finprod_localFactor :
    discriminant R K L =
      discriminantLocalFactorProd (R := R) (K := K) (L := L) :=
  by
    unfold discriminantLocalFactorProd
    simp_rw [discriminantLocalFactor_eq_maxPowDividing]
    exact (Ideal.finprod_heightOneSpectrum_factorization
      (Ideal.discriminant_ne_bot R K L)).symm

end IsDedekindDomain
