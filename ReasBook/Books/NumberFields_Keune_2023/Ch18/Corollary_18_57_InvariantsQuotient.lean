/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Proposition_12_111_FixedPointQuotient
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.RepresentationTheory.Invariants

@[expose] public section

noncomputable section

universe u v w

namespace Representation

section InvariantsQuotient

variable {R : Type u} [CommRing R] {G : Type v} [Group G]
variable {V : Type w} [AddCommGroup V] [Module R V]

abbrev invariantsQuotient (ρ : Representation R G V) (H : Subgroup G) :
    Submodule R (V ⧸ ρ.invariants) :=
  (invariants (ρ.comp H.subtype)).map (Submodule.mkQ ρ.invariants)

/-- Defining equation of the subquotient `A^H ⧸ A^G`: it is the image of the invariant submodule
`A^H = invariants (ρ.comp H.subtype)` under the projection `Submodule.mkQ ρ.invariants`. -/
theorem invariantsQuotient_def (ρ : Representation R G V) (H : Subgroup G) :
    invariantsQuotient ρ H =
      (invariants (ρ.comp H.subtype)).map (Submodule.mkQ ρ.invariants) := rfl

theorem mem_invariantsQuotient (ρ : Representation R G V) (H : Subgroup G)
    (x : V ⧸ ρ.invariants) :
    x ∈ invariantsQuotient ρ H ↔
      ∃ y : V, y ∈ invariants (ρ.comp H.subtype) ∧ Submodule.mkQ ρ.invariants y = x := Iff.rfl

theorem invariants_le_invariants_comp (ρ : Representation R G V) (H : Subgroup G) :
    ρ.invariants ≤ invariants (ρ.comp H.subtype) := by
  intro x hx h
  exact hx (h : G)

theorem fixedByQuotient_eq_invariantsQuotient_zpowers (ρ : Representation R G V) (σ : G) :
    fixedByQuotient ρ σ = invariantsQuotient ρ (Subgroup.zpowers σ) := rfl

end InvariantsQuotient

end Representation
