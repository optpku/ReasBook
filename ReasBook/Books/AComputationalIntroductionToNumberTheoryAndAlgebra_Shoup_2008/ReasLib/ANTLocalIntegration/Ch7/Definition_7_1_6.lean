/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GroupWithZero.Basic
public import Mathlib.Algebra.Ring.Defs

/-!
# Definition 7.1.6: trivial and non-trivial rings

Shoup, §7.1: a ring `R` may be *trivial*, meaning that it consists of the single element `0_R`, so
that `0_R + 0_R = 0_R` and `0_R * 0_R = 0_R`. If `R` is trivial then `0_R = 1_R`; conversely, if
`0_R = 1_R` then for all `a : R` one has `a = 1_R * a = 0_R * a = 0_R`, so `R` is trivial.

Clause mapping: "consists of the single element `0_R`", and hence `0 + 0 = 0`, `0 * 0 = 0`, is
exactly `Subsingleton R` (`Subsingleton.elim` identifies all elements, in particular with `0`). The
equivalence "trivial ↔ `1_R = 0_R`" is the canonical mathlib statement
`subsingleton_iff_zero_eq_one : (0 : M₀) = 1 ↔ Subsingleton M₀` at the `MulZeroOneClass` level;
at the ring level the main labeled theorem below restates it with the source's ordering
`1_R = 0_R`.

Throughout Chapter 7 "ring" means commutative ring with unity, i.e. `[CommRing R]`
(Definition 7.1.1); no non-triviality or decidable-equality assumption is made.
No new owner is introduced: `Subsingleton` is the canonical notion of a trivial ring.
-/

universe u

public section

/-- For a commutative ring `R`, triviality (`Subsingleton R`) is equivalent to `1_R = 0_R`. -/
theorem trivialRing_iff_one_eq_zero {R : Type u} [CommRing R] :
    Subsingleton R ↔ (1 : R) = 0 :=
  sorry

/-- If `R` is a trivial commutative ring then `1_R = 0_R`. -/
theorem trivialRing_one_eq_zero {R : Type u} [CommRing R] (h : Subsingleton R) :
    (1 : R) = 0 :=
  sorry

/-- A commutative ring `R` with `1_R = 0_R` is trivial. -/
theorem trivialRing_of_one_eq_zero {R : Type u} [CommRing R] (h : (1 : R) = 0) :
    Subsingleton R :=
  sorry

/-
Definition 7.1.6: the canonical mathlib owner. `Subsingleton R` expresses that `R` consists of the
single element `0_R` (hence `0_R + 0_R = 0_R` and `0_R * 0_R = 0_R`), and the equivalence with
`0_R = 1_R` is `subsingleton_iff_zero_eq_one`.
-/
#check @subsingleton_iff_zero_eq_one
#check @eq_zero_of_zero_eq_one
#check @Subsingleton.elim
