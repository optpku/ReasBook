/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Definition_7_30
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Polynomial.GaussLemma

@[expose] public section

namespace Polynomial

universe u v

variable {R : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
variable {K : Type v} [Field K] [Algebra R K] [IsFractionRing R K]

theorem IsMonicEisensteinAt.irreducible_map {𝔭 : Ideal R} {f : R[X]}
    (hf : f.IsMonicEisensteinAt 𝔭) (h𝔭 : 𝔭.IsPrime) (hn : 0 < f.natDegree) :
    Irreducible (f.map (algebraMap R K)) :=
  (hf.monic.irreducible_iff_irreducible_map_fraction_map (K := K)).mp
    ((hf.toIsEisensteinAt h𝔭.ne_top).irreducible h𝔭 hf.monic.isPrimitive hn)

end Polynomial
