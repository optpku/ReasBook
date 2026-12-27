/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.RamificationInertia.Inertia

@[expose] public section

open scoped NumberField

namespace NumberField

/-- The residue class degree of a prime ideal over the base ring ℤ. -/
noncomputable def absoluteResidueClassDegree {K : Type*} [Field K]
    (p : Ideal (𝓞 K)) [p.IsPrime] : ℕ :=
  p.inertiaDeg ℤ

end NumberField
