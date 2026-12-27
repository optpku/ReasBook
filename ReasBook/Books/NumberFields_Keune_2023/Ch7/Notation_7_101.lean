/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch7.Remark_7_96
public import Mathlib.Algebra.Group.Subgroup.MulOpposite

@[expose] public section

open QuotientGroup (rightRel)
open MulAction.orbitRel.Quotient (orbit)

universe u

namespace QuotientGroup

variable {G : Type u} [Group G]

abbrev rightCosetOrbit (H Z : Subgroup G) : Type u :=
  MulAction.orbitRel.Quotient Z.op (Quotient (rightRel H))

def rightCosetOrbitMk (H Z : Subgroup G) (σ : G) : rightCosetOrbit H Z :=
  Quotient.mk'' (Quotient.mk'' σ)

theorem orbit_rightCosetOrbitMk (H Z : Subgroup G) (σ : G) :
    orbit (rightCosetOrbitMk H Z σ) =
      MulAction.orbit Z.op (Quotient.mk'' σ) := rfl

end QuotientGroup
