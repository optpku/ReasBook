/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Localization.AsSubring
public import Mathlib.Algebra.Group.Submonoid.Basic

@[expose] public section

noncomputable section

open scoped nonZeroDivisors

universe u v

namespace IsDedekindDomain

variable {R : Type u} [CommRing R] [IsDedekindDomain R]

def primeComplInter (P : Set (HeightOneSpectrum R)) : Submonoid R :=
  ⨅ p, ⨅ (_ : p ∈ P), p.asIdeal.primeCompl

def localizationAt (P : Set (HeightOneSpectrum R)) (K : Type v) [Field K] [Algebra R K]
    [IsFractionRing R K] : Subalgebra R K :=
  Set.integer Pᶜ K

end IsDedekindDomain
