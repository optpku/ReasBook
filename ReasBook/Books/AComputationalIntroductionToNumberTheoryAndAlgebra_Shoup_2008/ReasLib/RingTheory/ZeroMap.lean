/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.GroupWithZero.NeZero

/-!
# The zero map on a ring

The zero map `ρ x = 0` on a ring `R` preserves zero, addition, and multiplication, so it is a
non-unital ring homomorphism. It is a unital ring homomorphism exactly when `0 = 1` in `R`;
in particular, over a nontrivial ring the zero map fails to preserve `1`.
-/

public section

universe u

namespace ReasLib

/-- A ring `R` admits a unital ring endomorphism sending every element to `0` if and only if
`0 = 1` in `R`. Thus the zero self-map is unital precisely for the trivial ring. -/
theorem exists_ringHom_of_eq_zero_iff (R : Type u) [Ring R] :
    (∃ f : R →+* R, ∀ x : R, f x = 0) ↔ (0 : R) = 1 :=
  sorry

/-- For a nontrivial ring `R`, no unital ring endomorphism `f : R →+* R` whose underlying
function is the zero map preserves `1`: necessarily `f 1 ≠ 1`. -/
theorem zeroMap_not_map_one (R : Type u) [Ring R] [Nontrivial R] (f : R →+* R)
    (hf : ∀ x : R, f x = 0) : f 1 ≠ 1 :=
  sorry

end ReasLib
