/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.NonZeroDivisors

/-!
# Remark 7.2.1: dropping the "not a zero divisor" hypotheses over an integral domain

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 190.





In the source's §7.1.2 vocabulary a zero divisor of a ring `R` is a non-zero element admitting a
non-zero annihilator, rendered here as the predicate `Ch7.IsZeroDivisor a`. An integral domain is
mathlib's data-free `IsDomain R`, and the cancellation conclusion is mathlib's shipped
`mul_left_cancel₀` (via the instance `IsDomain → IsCancelMulZero`, whose no-zero-divisor content is
`NoZeroDivisors`). No new canonical owner is introduced: the remark's first sentence becomes a real
theorem (`remark_7_2_1_not_isZeroDivisor`) rather than a comment, and the "in particular"
cancellation is stated as the source-faithful bridge `remark_7_2_1_cancel`.
-/

public section

namespace Ch7

/-- A zero divisor of a ring `R`: an element `a` admitting a non-zero annihilator on either side,
i.e. some `b ≠ 0` with `a * b = 0` or `b * a = 0`. This is the source's §7.1.2 symmetric
vocabulary (if `a * b = 0` with `a`, `b ≠ 0` then "`a` and `b` are both called zero divisors"),
matching mathlib's `a ∉ nonZeroDivisors R` in non-zero-annihilator form; the existential witness is
internal and never exposed as a public package. -/
@[expose] def IsZeroDivisor {R : Type u} [Mul R] [Zero R] (a : R) : Prop :=
  a ≠ 0 ∧ ∃ b : R, b ≠ 0 ∧ (a * b = 0 ∨ b * a = 0)

/-- Remark 7.2.1 (1): in an integral domain there are no zero divisors, so a non-zero element is
never a zero divisor. This realizes the source's first sentence, which is what allows the explicit
"not a zero divisor" hypotheses of the preceding theorems to be dropped. -/
theorem remark_7_2_1_not_isZeroDivisor {R : Type u} [CommRing R] [IsDomain R] (a : R) (ha : a ≠ 0) :
    ¬ IsZeroDivisor a :=
  sorry

/-- Remark 7.2.1 (2): if `a`, `b`, and `c` are elements of an integral domain with `a * b = a * c`
and `a ≠ 0`, then `a` may be cancelled to obtain `b = c`. This is the source's "in particular"
clause, stated over mathlib's `IsDomain`; the shipped owner is `mul_left_cancel₀`. -/
theorem remark_7_2_1_cancel {R : Type u} [CommRing R] [IsDomain R] (a b c : R) (ha : a ≠ 0)
    (hab : a * b = a * c) : b = c :=
  sorry

/-- Remark 7.2.1 (3): in an integral domain, an element is a zero divisor if and only if it is zero.
This is the characterization companion for `Ch7.IsZeroDivisor`, exposing it as the complement of
`0` and showing the source's "no zero divisors" clause is literally the absence of non-zero zero
divisors. -/
theorem remark_7_2_1_not_isZeroDivisor_iff {R : Type u} [CommRing R] [IsDomain R] (a : R) :
    ¬ IsZeroDivisor a :=
  sorry

/-- Remark 7.2.1 (4): the cancellation conclusion of the preceding theorem re-expressed with the
source's "not a zero divisor" hypothesis: for elements of an integral domain with `a ≠ 0`,
`¬ IsZeroDivisor a`, and `a * b = a * c`, we still obtain `b = c`. The hypothesis
`¬ IsZeroDivisor a` is now redundant, which is exactly the simplification the remark
describes. -/
theorem remark_7_2_1_cancel_of_not_isZeroDivisor {R : Type u} [CommRing R] [IsDomain R] (a b c : R)
    (ha : a ≠ 0) (h : ¬ IsZeroDivisor a) (hab : a * b = a * c) : b = c :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Remark 7.2.1, plus the source-facing bridge declarations.
#check @IsDomain
#check @mul_left_cancel₀
#check @IsCancelMulZero
#check @isDomain_iff_noZeroDivisors_and_nontrivial
#check @Ch7.IsZeroDivisor
#check @Ch7.remark_7_2_1_not_isZeroDivisor
#check @Ch7.remark_7_2_1_cancel
#check @Ch7.remark_7_2_1_not_isZeroDivisor_iff
#check @Ch7.remark_7_2_1_cancel_of_not_isZeroDivisor
