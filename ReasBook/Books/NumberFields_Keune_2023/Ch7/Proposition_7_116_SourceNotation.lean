/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Proposition_7_116_Coordinate

@[expose] public section

noncomputable section

namespace Ideal

section

variable {R K L S : Type*} [CommRing R] [instIsDedekindDomain : IsDedekindDomain R]
  [instHasFiniteQuotients : Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [instIsFractionRing : IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]
  [CommRing S] [instIsDedekindDomainS : IsDedekindDomain S] [Algebra R S] [Algebra S L]
  [IsScalarTower R S L]
  [instIsIntegralClosure : IsIntegralClosure S R L]
  [MulSemiringAction Gal(L/K) S]

include R K L S

noncomputable def inertiaUnitsHomOf (q : Ideal S) [q.IsMaximal]
    {v : IsDedekindDomain.HeightOneSpectrum S} (hv : v.asIdeal = q) (π : S)
    (h_pi : v.intValuation π = WithZero.exp (-1 : ℤ)) :
    q.inertia Gal(L/K) →* (S ⧸ q)ˣ :=
  inertiaUnitsHom (R := R) (K := K) (L := L) (S := S) (v := v) (q := q) (hv := hv)
    (π := π) (h_pi := h_pi)

end

end Ideal
