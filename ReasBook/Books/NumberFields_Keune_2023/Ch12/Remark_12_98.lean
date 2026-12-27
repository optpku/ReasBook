/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_107_Idempotents
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TwoSidedIdeal.Operations

@[expose] public noncomputable section

open scoped MonoidAlgebra

namespace Metacyclic

def normSigmaIdeal_12_98 (R : Type*) [CommRing R] {G : Type*} [Group G] [Fintype G]
    (σ : G) : TwoSidedIdeal R[G] :=
  TwoSidedIdeal.span ({MonoidAlgebra.normElementMap R (Subgroup.zpowers σ)} : Set R[G])

abbrev normSigmaQuotient_12_98 (R : Type*) [CommRing R] {G : Type*} [Group G] [Fintype G]
    (σ : G) := (normSigmaIdeal_12_98 R σ).ringCon.Quotient

abbrev normSigmaQuotientMap_12_98 (R : Type*) [CommRing R] {G : Type*} [Group G] [Fintype G]
    (σ : G) : R[G] →+* normSigmaQuotient_12_98 R σ :=
  (normSigmaIdeal_12_98 R σ).ringCon.mk'

def quotientEpsilon_12_98 (R : Type*) [CommRing R] {G : Type*} [Group G] [Fintype G]
    (p g j : ℕ) (σ ρ : G) : normSigmaQuotient_12_98 R σ :=
  normSigmaQuotientMap_12_98 R σ (epsilonPow R p g j σ ρ)

end Metacyclic
