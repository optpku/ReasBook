/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_32_Herbrand

@[expose] public section

noncomputable section

open CategoryTheory

universe u

namespace Rep.FiniteCyclicGroup

variable {R G : Type u} [CommRing R] [CommGroup G] [Fintype G] (A : Rep R G) (g : G)

def IsDefinedHerbrandQuotient : Prop :=
  Finite (subCompNormHom A g).homology ∧ Finite (normHomCompSub A g).homology

end Rep.FiniteCyclicGroup
