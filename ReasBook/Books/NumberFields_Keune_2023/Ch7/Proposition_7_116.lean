/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Proposition_7_116_SourceNotation

/-! # Proposition 7.58 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

open scoped Pointwise

namespace Ideal

variable {R K L S : Type*} [CommRing R] [instIsDedekindDomain : IsDedekindDomain R]
  [instHasFiniteQuotients : Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [instIsFractionRing : IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]
  [CommRing S] [instIsDedekindDomainS : IsDedekindDomain S] [Algebra R S] [Algebra S L]
  [IsScalarTower R S L]
  [instIsIntegralClosure : IsIntegralClosure S R L]
  [MulSemiringAction Gal(L/K) S]

include instIsDedekindDomain instHasFiniteQuotients instIsFractionRing instIsIntegralClosure
  instIsDedekindDomainS

noncomputable def inertiaUnitsHom_range {q : Ideal S} [q.IsMaximal]
    {v : IsDedekindDomain.HeightOneSpectrum S} (hv : v.asIdeal = q) {π : S}
    (h_pi : v.intValuation π = WithZero.exp (-1 : ℤ))
    (hnorm : (((q ^ 2).inertia Gal(L/K)).subgroupOf (q.inertia Gal(L/K))).Normal) :
    ((Ideal.inertia Gal(L/K) q) ⧸
        ((q ^ 2).inertia Gal(L/K)).subgroupOf (q.inertia Gal(L/K))) ≃*
      (inertiaUnitsHomOf (R := R) (K := K) (L := L) q hv π h_pi).range := by
  let f := inertiaUnitsHom (R := R) (K := K) (L := L) q hv π h_pi
  exact (QuotientGroup.quotientMulEquivOfEq (inertiaUnitsHom_ker
    (R := R) (K := K) (L := L) hv h_pi).symm).trans (QuotientGroup.quotientKerEquivRange f)

end Ideal
