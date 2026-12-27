/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_107_NormElement
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Invariants

@[expose] public section

noncomputable section

open scoped MonoidAlgebra

universe u v w

namespace Representation

section NormImage

variable {R : Type u} [CommSemiring R] {G : Type v} [Group G] [Fintype G]
variable {V : Type w} [AddCommMonoid V] [Module R V]

def normImage (ρ : Representation R G V) (H : Subgroup G) : Submodule R V :=
  LinearMap.range (ρ.asAlgebraHom (MonoidAlgebra.normElementMap R H))

end NormImage

section FixedBy

variable {R : Type u} [CommRing R] {G : Type v} [Group G]
variable {V : Type w} [AddCommGroup V] [Module R V]

def fixedBy (ρ : Representation R G V) (σ : G) : Submodule R V :=
  invariants (ρ.comp (Subgroup.zpowers σ).subtype)

end FixedBy

section NormImageQuotient

variable {R : Type u} [CommRing R] {G : Type v} [Group G] [Fintype G]
variable {V : Type w} [AddCommGroup V] [Module R V]

abbrev normImageQuotient (ρ : Representation R G V) (H K : Subgroup G) :
    Submodule R (V ⧸ normImage ρ K) :=
  (normImage ρ H).map (Submodule.mkQ (normImage ρ K))

end NormImageQuotient

end Representation
