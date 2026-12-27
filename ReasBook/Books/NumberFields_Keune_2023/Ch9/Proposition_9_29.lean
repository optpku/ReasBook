/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

/-! # Proposition 9.19 · Keune, *Number Fields* -/

@[expose] public section

universe u

namespace CharacterGroup

instance instIsCyclicMonoidHomUnits (G : Type u) [CommGroup G] [Finite G] [IsCyclic G] :
    IsCyclic (G →* ℂˣ) :=
  ((IsCyclic.monoidHom_equiv_self G ℂ).some.isCyclic).mpr inferInstance

theorem card_monoidHom_units (G : Type u) [CommGroup G] [Finite G] [IsCyclic G] :
    Nat.card (G →* ℂˣ) = Nat.card G :=
  Nat.card_congr (IsCyclic.monoidHom_equiv_self G ℂ).some.toEquiv

theorem nonempty_mulEquiv_rootsOfUnity (G : Type u) [CommGroup G] [Finite G] [IsCyclic G] :
    Nonempty ((G →* ℂˣ) ≃* rootsOfUnity (Nat.card G) ℂ) :=
  ⟨(IsCyclic.monoidHom_mulEquiv_rootsOfUnity G ℂˣ).some.trans
    (rootsOfUnityUnitsMulEquiv ℂ (Nat.card G))⟩

/-- In the cyclic case the dual is (noncanonically) isomorphic to the group itself,
`C_n^∨ ≃* C_n`. This is the transport surface for later uses of the cyclic case, for instance
the cyclic input to `A^∨ ≅ A` for finite abelian `A`. -/
theorem nonempty_mulEquiv_self (G : Type u) [CommGroup G] [Finite G] [IsCyclic G] :
    Nonempty ((G →* ℂˣ) ≃* G) :=
  IsCyclic.monoidHom_equiv_self G ℂ

end CharacterGroup
