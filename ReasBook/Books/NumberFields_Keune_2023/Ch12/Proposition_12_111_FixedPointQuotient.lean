/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_110_NormImage
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RepresentationTheory.Invariants

@[expose] public section

noncomputable section

universe u v w

namespace Representation

section FixedByQuotient

variable {R : Type u} [CommRing R] {G : Type v} [Group G]
variable {V : Type w} [AddCommGroup V] [Module R V]

abbrev fixedByQuotient (ρ : Representation R G V) (σ : G) :
    Submodule R (V ⧸ ρ.invariants) :=
  (fixedBy ρ σ).map (Submodule.mkQ ρ.invariants)

end FixedByQuotient

section InvariantsEqNormImage

variable {R : Type u} [CommRing R] {G : Type v} [Group G] [Fintype G]
variable {V : Type w} [AddCommGroup V] [Module R V]

end InvariantsEqNormImage

end Representation
