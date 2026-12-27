/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.Algebra.GroupWithZero.WithZero

@[expose] public section

noncomputable section

open scoped WithZero nonZeroDivisors

universe u v

namespace IsDedekindDomain

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

namespace HeightOneSpectrum

def idealValuation (p : HeightOneSpectrum R) (𝔞 : Ideal R) : ℤᵐ⁰ :=
  WithZero.exp (-(multiplicity p.asIdeal 𝔞 : ℤ))

end HeightOneSpectrum

end IsDedekindDomain
