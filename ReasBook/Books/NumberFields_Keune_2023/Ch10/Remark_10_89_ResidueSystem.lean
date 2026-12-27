/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Basic

@[expose] public section

universe u

namespace Ideal

def IsResidueSystem {R : Type u} [CommRing R] (I : Ideal R) (S : Set R) : Prop :=
  ∀ y : R ⧸ I, ∃! s : R, s ∈ S ∧ Ideal.Quotient.mk I s = y

end Ideal
