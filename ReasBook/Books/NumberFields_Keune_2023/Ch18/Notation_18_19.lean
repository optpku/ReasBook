/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.Algebra.Group.Subgroup.Lattice

@[expose] public section

noncomputable section

universe u v

namespace NumberField

open Representation

def invariantSum {G : Type u} [Group G] {A : Type v} [AddCommGroup A]
    (ρ : Representation ℤ G A) : Submodule ℤ A :=
  ⨆ (U : {U : Subgroup G // U ≠ ⊥}), invariants (ρ.comp U.1.subtype)

end NumberField
