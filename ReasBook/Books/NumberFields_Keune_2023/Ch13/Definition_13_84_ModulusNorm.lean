/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_32_ResidueClassGroup
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic

@[expose] public section

open scoped NumberField

noncomputable section

universe u

namespace NumberField

section

variable {K : Type u} [Field K]

namespace Modulus

variable [NumberField K]

def cardOfModulus (𝔪 : Modulus K) : ℕ :=
  Nat.card (𝔪.primeToSubgroup ⧸ 𝔪.oneModSubgroup.subgroupOf 𝔪.primeToSubgroup)

def realPlaces (𝔪 : Modulus K) : Set (InfinitePlace K) :=
  {w | w ∈ 𝔪.infinitePart ∧ w.IsReal}

def nrRealPlaces (𝔪 : Modulus K) : ℕ :=
  Nat.card 𝔪.realPlaces

def normOfModulus (𝔪 : Modulus K) : ℕ :=
  2 ^ 𝔪.nrRealPlaces * Ideal.absNorm 𝔪.finitePart

@[simp]
theorem normOfModulus_def (𝔪 : Modulus K) :
    𝔪.normOfModulus = 2 ^ 𝔪.nrRealPlaces * Ideal.absNorm 𝔪.finitePart :=
  rfl

theorem nrRealPlaces_def {K : Type u} [Field K] (𝔪 : Modulus K) :
    𝔪.nrRealPlaces = Nat.card { w : InfinitePlace K // w ∈ 𝔪.infinitePart ∧ w.IsReal } := rfl

theorem mem_realPlaces {K : Type u} [Field K] (𝔪 : Modulus K)
    {w : InfinitePlace K} :
    w ∈ 𝔪.realPlaces ↔ w ∈ 𝔪.infinitePart ∧ w.IsReal :=
  Iff.rfl

theorem cardOfModulus_eq_index (𝔪 : Modulus K) :
    𝔪.cardOfModulus = (𝔪.oneModSubgroup.subgroupOf 𝔪.primeToSubgroup).index := rfl

end Modulus

end

end NumberField
