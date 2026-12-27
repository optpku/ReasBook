/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
public import Mathlib.Tactic.MkIffOfInductiveProp

@[expose] public section

universe u

noncomputable section

open scoped NumberField

namespace NumberField.Units

variable {K : Type u} [Field K]

@[mk_iff]
structure IsFundamentalUnit (w : InfinitePlace K) (ε : (𝓞 K)ˣ) : Prop where

  one_lt : 1 < w ε

  closure_pair_eq_top : Subgroup.closure ({(-1 : (𝓞 K)ˣ), ε} : Set (𝓞 K)ˣ) = ⊤

def IsFundamentalUnit.ofClosure_eq_top {w : InfinitePlace K} {ε : (𝓞 K)ˣ} (hε : 1 < w ε)
    (h : Subgroup.closure ({(-1 : (𝓞 K)ˣ), ε} : Set (𝓞 K)ˣ) = ⊤) :
    IsFundamentalUnit w ε :=
  ⟨hε, h⟩

variable [NumberField K]

end NumberField.Units
