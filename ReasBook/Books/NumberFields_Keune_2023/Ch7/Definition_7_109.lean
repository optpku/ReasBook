/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
public import Mathlib.RingTheory.Localization.FractionRing

@[expose] public section

noncomputable section

open scoped Pointwise

namespace Ideal

universe u v w x

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x} [CommRing R] [IsDedekindDomain R]
  [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]
  [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L]
  [IsIntegralClosure S R L]
  [MulSemiringAction Gal(L/K) S]

def ramificationGroup (𝔮 : Ideal S) (i : ℕ) : Subgroup (MulAction.stabilizer Gal(L/K) 𝔮) :=
  ((𝔮 ^ (i + 1)).inertia Gal(L/K)).subgroupOf (MulAction.stabilizer Gal(L/K) 𝔮)

end Ideal
