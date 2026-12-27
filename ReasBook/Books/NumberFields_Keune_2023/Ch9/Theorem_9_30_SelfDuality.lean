/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.FiniteAbelian.Duality
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import NumberFields_Keune_2023.Ch9.Definition_9_20_CharacterGroup

universe u

@[expose] public section

namespace CharacterGroup

noncomputable def monoidHomMulEquivSelfOfFinite (A : Type u) [CommGroup A] [Finite A] :
    characterGroup A ≃* A :=
  (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ).some

/-- The laid-out value of `monoidHomMulEquivSelfOfFinite`: for every character `χ : A^∨`,
`monoidHomMulEquivSelfOfFinite A χ` is the value of mathlib's chosen self-duality
equivalence on `χ`. -/
theorem monoidHomMulEquivSelfOfFinite_apply (A : Type u) [CommGroup A] [Finite A]
    (χ : characterGroup A) :
    monoidHomMulEquivSelfOfFinite A χ =
      (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity A ℂ).some χ :=
  rfl

theorem monoidHomMulEquivSelfOfFinite_apply_symm (A : Type u) [CommGroup A] [Finite A]
    (a : characterGroup A) :
    (monoidHomMulEquivSelfOfFinite A).symm (monoidHomMulEquivSelfOfFinite A a) = a :=
  (monoidHomMulEquivSelfOfFinite A).symm_apply_apply a

theorem monoidHomMulEquivSelfOfFinite_apply_punit (χ : characterGroup (PUnit : Type u)) :
    monoidHomMulEquivSelfOfFinite (PUnit : Type u) χ = PUnit.unit :=
  Subsingleton.elim _ _

end CharacterGroup
