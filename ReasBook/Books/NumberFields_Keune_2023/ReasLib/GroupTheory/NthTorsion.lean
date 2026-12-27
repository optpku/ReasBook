/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Subgroup.Ker

@[expose] public section

universe u

namespace Subgroup

variable {G : Type u} [CommGroup G]

def nthTorsion (n : ℕ) : Subgroup G := (powMonoidHom n).ker

end Subgroup
