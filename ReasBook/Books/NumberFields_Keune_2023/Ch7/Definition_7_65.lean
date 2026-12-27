/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Ideal.Pointwise
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Valuation.RamificationGroup

@[expose] public section

noncomputable section

open scoped Pointwise

universe u v w x

variable {R : Type u} {K : Type v} {L : Type w} {S : Type x}

variable [CommRing R] [IsDedekindDomain R] [Ring.HasFiniteQuotients R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field L] [Algebra K L] [Algebra R L] [IsScalarTower R K L] [FiniteDimensional K L]
  [IsGalois K L]
  [CommRing S] [Algebra R S] [Algebra S L] [IsScalarTower R S L] [IsIntegralClosure S R L]
  [MulSemiringAction Gal(L/K) S]

namespace Ideal

def decompositionGroup (q : _root_.Ideal S) : Subgroup Gal(L/K) :=
  MulAction.stabilizer Gal(L/K) q

omit [FiniteDimensional K L] [IsGalois K L] [Algebra S L] [IsScalarTower R S L] in

theorem mem_decompositionGroup_iff (q : _root_.Ideal S) (σ : Gal(L/K)) :
    σ ∈ decompositionGroup q ↔ σ • q = q :=
  MulAction.mem_stabilizer_iff

def decompositionField (q : _root_.Ideal S) : IntermediateField K L :=
  IntermediateField.fixedField (decompositionGroup q)

end Ideal

end
