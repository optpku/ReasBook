/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.Algebra.Ring.Commute
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Exercise 7.4.2: the quadratic formula over a field

Shoup, §7.5 "Rings" (source prose labels this EXERCISE 7.17, carried under this item's label
`Exercise 7.4.2`). Let `F` be a field.

(a) For all `b : F`, `b ^ 2 = 1` if and only if `b = ±1`.
(b) For all `a b : F`, `a ^ 2 = b ^ 2` if and only if `a = ±b`.
(c) If `F` has characteristic other than `2`, then for all `a b c : F` with `a ≠ 0`, the
polynomial `g := a X ^ 2 + b X + c ∈ F[X]` has a root in `F` if and only if there exists
`e : F` with `e ^ 2 = d`, where `d := b ^ 2 - 4 * a * c` is the discriminant of `g`; in that
case the roots of `g` are `(-b ± e) / (2 * a)`.

The exercise introduces no new mathematical object: clause (a) is shipped mathlib
`sq_eq_one_iff`, clause (b) is `sq_eq_sq_iff_eq_or_eq_neg`, and clause (c) reads the source's
discriminant `d := b ^ 2 - 4 * a * c` through canonical `discrim a b c`, the polynomial `g`
through `Polynomial.C a * X ^ 2 + Polynomial.C b * X + Polynomial.C c`, and "has a root"
through `Polynomial.IsRoot`, with the root-formula content owned by `quadratic_eq_zero_iff`,
`exists_quadratic_eq_zero`, and `quadratic_ne_zero_of_discrim_ne_sq`. The main entries are
therefore thin, atomic, source-facing bridge theorems fixing the source's quantifiers and
hypotheses; the shipped owners are recorded by the trailing `#check` block rather than restated.

Clause (c) has two independent top-level clauses — root existence iff the discriminant is a
square, and the description of the roots in the case a square-root witness exists — so it is
split into the atomic entries `..._hasRoot_iff_exists_sq_eq_discrim` and `..._roots_eq`. The
source's characteristic hypothesis is the typeclass binder `[NeZero (2 : F)]`; a caller proving
`[CharZero F]` discharges it through the shipped instance `CharZero.NeZero.two`.

Statements only; the deferred proof bodies are exactly `:= sorry`.
-/

public section

namespace Ch7

open Polynomial

/-- Exercise 7.4.2 (a). For every element `b` of a field `F`, `b ^ 2 = 1` if and only if
`b = 1` or `b = -1`, the source's `b = ±1`. Source-facing bridge over the shipped
`sq_eq_one_iff`. -/
theorem exercise_7_4_2_sq_eq_one_iff (b : F) [Field F] : b ^ 2 = 1 ↔ b = 1 ∨ b = -1 := sorry

/-- Exercise 7.4.2 (b). For all `a b : F` in a field `F`, `a ^ 2 = b ^ 2` if and only if
`a = b` or `a = -b`, the source's `a = ±b`. Source-facing bridge over the shipped
`sq_eq_sq_iff_eq_or_eq_neg`. -/
theorem exercise_7_4_2_sq_eq_sq_iff_eq_or_eq_neg (a b : F) [Field F] :
    a ^ 2 = b ^ 2 ↔ a = b ∨ a = -b := sorry

/-- Exercise 7.4.2 (c) (1). Let `F` be a field of characteristic other than `2` and let
`a b c : F` with `a ≠ 0`. The polynomial `g := C a * X ^ 2 + C b * X + C c` over `F` has a root
in `F` if and only if its discriminant `discrim a b c = b ^ 2 - 4 * a * c` is a square, i.e.
there exists `e : F` with `e ^ 2 = discrim a b c`. Source-facing bridge over
`exists_quadratic_eq_zero` and `quadratic_ne_zero_of_discrim_ne_sq`. -/
theorem exercise_7_4_2_hasRoot_iff_exists_sq_eq_discrim (a b c : F) [Field F] [NeZero (2 : F)]
    (ha : a ≠ 0) :
    (∃ x, (C a * X ^ 2 + C b * X + C c).IsRoot x) ↔ ∃ e, e ^ 2 = discrim a b c := sorry

/-- Exercise 7.4.2 (c) (2). With `F`, `a b c` as in clause (c) (1) and a square-root witness
`e : F` of the discriminant (`discrim a b c = e ^ 2`), the roots of
`g := C a * X ^ 2 + C b * X + C c` in `F` are exactly `(-b + e) / (2 * a)` and
`(-b - e) / (2 * a)`, the source's `(-b ± e) / (2 * a)`.
Source-facing bridge over `quadratic_eq_zero_iff`. -/
theorem exercise_7_4_2_roots_eq (a b c : F) [Field F] [NeZero (2 : F)] (ha : a ≠ 0) {e : F}
    (he : discrim a b c = e ^ 2) (x : F) :
    (C a * X ^ 2 + C b * X + C c).IsRoot x ↔
      x = (-b + e) / (2 * a) ∨ x = (-b - e) / (2 * a) := sorry

end Ch7

end

-- Shipped canonical owners of the source objects, recorded for provenance:
#check @discrim
#check @quadratic_eq_zero_iff
#check @exists_quadratic_eq_zero
#check @quadratic_ne_zero_of_discrim_ne_sq
#check @sq_eq_one_iff
#check @sq_eq_sq_iff_eq_or_eq_neg
#check @Polynomial.IsRoot
#check @Polynomial.IsRoot.def
#check @Ch7.exercise_7_4_2_sq_eq_one_iff
#check @Ch7.exercise_7_4_2_sq_eq_sq_iff_eq_or_eq_neg
#check @Ch7.exercise_7_4_2_hasRoot_iff_exists_sq_eq_discrim
#check @Ch7.exercise_7_4_2_roots_eq
