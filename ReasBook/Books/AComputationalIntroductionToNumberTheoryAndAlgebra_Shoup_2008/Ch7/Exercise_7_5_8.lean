/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.SModEq.Basic

/-!
Exercise 7.5.8 (source Exercise 7.32): let `I` be an ideal of a ring `R`, let `x y : R`
with `x ≡ y [SMOD I]`, and let `g : R[X]`. Then `g.eval x ≡ g.eval y [SMOD I]`.

This is exactly the canonical mathlib theorem `SModEq.eval`, so no new declaration is
introduced. -/

/- Exercise 7.5.8: for an ideal `I` of a commutative ring `R`, if `x ≡ y [SMOD I]` then
every polynomial `g : Polynomial R` satisfies `g.eval x ≡ g.eval y [SMOD I]`; this is the canonical
mathlib theorem `SModEq.eval`. -/
#check (SModEq.eval : ∀ {R : Type*} [CommRing R] {I : Ideal R} {x y : R},
  x ≡ y [SMOD I] → ∀ g : Polynomial R, g.eval x ≡ g.eval y [SMOD I])
