/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Lattice.Nat
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section

noncomputable section

universe u

namespace IsCyclotomicExtension.Rat

open DirichletCharacter

def charConductor {N : ℕ} (X : Subgroup (DirichletCharacter ℂ N)) [Fintype X] : ℕ :=
  (X : Set (DirichletCharacter ℂ N)).toFinset.lcm fun χ ↦ χ.conductor

variable {N : ℕ} (X : Subgroup (DirichletCharacter ℂ N)) [Fintype X]

variable (N : ℕ) [NeZero N] (L : Type u) [Field L] [NumberField L]
  [IsCyclotomicExtension {N} ℚ L] [IsAbelianGalois ℚ L]

def fieldConductor (K : IntermediateField ℚ L) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ ∀ χ ∈ intermediateFieldEquivSubgroupChar N L ℂ K, χ.conductor ∣ m}

variable {N L}

noncomputable instance intermediateFieldEquivSubgroupChar_fintype (K : IntermediateField ℚ L) :
    Fintype (intermediateFieldEquivSubgroupChar N L ℂ K) :=
  Fintype.ofFinite _

end IsCyclotomicExtension.Rat
