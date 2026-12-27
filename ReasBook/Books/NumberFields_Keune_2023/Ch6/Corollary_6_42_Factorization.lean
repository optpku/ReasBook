/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.Algebra.BigOperators.Finprod

@[expose] public section

noncomputable section

universe u

namespace IsDedekindDomain

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

def maxPowDividingProd (P : Set (HeightOneSpectrum R)) (𝔞 : Ideal R) : Ideal R :=
  ∏ᶠ v ∈ P, v.maxPowDividing 𝔞

end IsDedekindDomain
