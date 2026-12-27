/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Remark_12_107_NormElement
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

noncomputable section

open scoped MonoidAlgebra

universe u v

namespace Metacyclic

variable {G : Type v} [Group G] [Fintype G]

def theta (g : ℕ) (σ : G) : G := σ * (σ ^ g)⁻¹

noncomputable def epsilon (R : Type u) [CommRing R] (p : ℕ) (σ : G) : MonoidAlgebra R G :=
  Ring.inverse (p : R) • MonoidAlgebra.normElementMap R (Subgroup.zpowers σ)

noncomputable def epsilonPow (R : Type u) [CommRing R] (p g j : ℕ) (σ ρ : G) :
    MonoidAlgebra R G :=
  Ring.inverse (p : R) •
    (MonoidAlgebra.normElementMap R (Subgroup.zpowers (theta g σ ^ j * ρ)) *
      (1 - MonoidAlgebra.of R G (σ ^ j)))

noncomputable def orthIdemFamily (R : Type u) [CommRing R] (p g : ℕ) (σ ρ : G) :
    Option (Fin (p - 1)) → MonoidAlgebra R G
  | none => epsilon R p σ
  | some j => (1 - epsilon R p σ) * epsilonPow R p g ((j : ℕ) + 1) σ ρ

end Metacyclic
