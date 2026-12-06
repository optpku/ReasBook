/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Basic
public import Mathlib.Data.Int.DivMod
import Mathlib.Tactic.Positivity

/-!
# Theorem 3.7.1 (book label `Theorem 3.1`): the single-digit quotient estimate
# `⌊x / y⌋ = ⌊x' / y'⌋`

Source §3.3.4 "Division with remainder" (item `Theorem 3.7.1`, whose printed book label is
**Theorem 3.1**). This is the `ℓ = 1` case of the quotient-digit computation: when `x` and `y`
have high-order decompositions against a common power of two,

`0 ≤ x = x' * 2 ^ n + s`, `0 < y = y' * 2 ^ n`, with `0 ≤ s < 2 ^ n` and `n ≥ 0`,

the floor quotient of `x` by `y` is exactly the quotient of their high-order parts:
`⌊x / y⌋ = ⌊x' / y'⌋`.

Notation bridge to Lean/mathlib:

* the source's floor quotient `⌊·/·⌋` on `ℤ` is `Int.ediv`, the Lean operator `x / y` (which agrees
  with `Int.fdiv`); this matches the chapter convention in `Ch3/Notation_3_4_2_QuoRem.lean` and the
  sibling §3.3.4 estimate `Ch3.ediv_highOrderDigit_bounds` in `Ch3/Theorem_3_7_2.lean`;
* the source's `2 ^ n` is the integer power `(2 : ℤ) ^ n`, well defined for every `n : ℕ` (the
  source's side condition `n ≥ 0` is automatic for an exponent living in `ℕ`);
* the source's `0 ≤ s < 2 ^ n` is stated with `s : ℤ`, which is equivalent to the source's integer
  range and keeps `2 ^ n` an integer;
* the divisor decomposition `y = y' * 2 ^ n` has no reminder term, so `y` is an exact multiple of
  `2 ^ n`; this is kept literally rather than weakened to the interval bound used inside the source
  proof.

The `_bounds` companion exposes the equivalent order form `x' * 2 ^ n ≤ x < (x' + 1) * 2 ^ n` that
the source proof actually consumes.
-/

-- Theorem 3.1: the canonical floor-quotient API on `ℤ` used to read `⌊·/·⌋`, and the
-- Euclidean-division / exact-multiple identities a proof of the estimate composes.
#check @Int.ediv
#check @Int.mul_ediv_add_emod
#check @Int.mul_ediv_cancel_left
#check @Int.mul_ediv_assoc
#check @Int.mul_ediv_le_mul_ediv_assoc
#check @Int.ediv_zero

public section

namespace Ch3

/-- Theorem 3.7.1 (book label `Theorem 3.1`): for integers `x, y` with `0 ≤ x`, `0 < y` and
high-order decompositions `x = x' * 2 ^ n + s` (with `0 ≤ s < 2 ^ n`) and `y = y' * 2 ^ n`, the
floor quotients agree: `⌊x / y⌋ = ⌊x' / y'⌋`, using `Int.ediv` for `⌊·/·⌋`.

The common power of two is positive. Since the low-order remainder is smaller than
that power, dividing `x` by the power first gives `x'`. Integer division by the
remaining factor `y'` then gives the required quotient. -/
theorem ediv_eq_ediv_highOrderDigit (x y x' y' s : ℤ) (n : ℕ)
    (hx : 0 ≤ x) (hy : 0 < y) (hxdecomp : x = x' * 2 ^ n + s)
    (hydecomp : y = y' * 2 ^ n)
    (hs : 0 ≤ s) (hs2 : s < 2 ^ n) :
    x / y = x' / y' := by
  have hn : (0 : ℤ) < 2 ^ n := by positivity
  have high : x / (2 : ℤ) ^ n = x' := by
    rw [hxdecomp, add_comm, Int.add_mul_ediv_right s x' hn.ne',
      Int.ediv_eq_zero_of_lt hs hs2, zero_add]
  rw [hydecomp, mul_comm y' _, ← Int.ediv_ediv_of_nonneg hn.le, high]

/-- Order-form view of the high-order digit hypotheses: from `x = x' * 2 ^ n + s`, `0 ≤ s` and
`s < 2 ^ n` the decomposition is equivalent to `x' * 2 ^ n ≤ x < (x' + 1) * 2 ^ n`, the reusable
inequality surface consumed by the quotient estimate. -/
theorem ediv_eq_ediv_highOrderDigit_bounds (x y x' y' s : ℤ) (n : ℕ)
    (hx : 0 ≤ x) (hy : 0 < y) (hxdecomp : x = x' * 2 ^ n + s) (hs : 0 ≤ s)
    (hs2 : s < 2 ^ n) :
    x' * 2 ^ n ≤ x ∧ x < (x' + 1) * 2 ^ n := by
  rw [hxdecomp, add_mul, one_mul]
  exact ⟨le_add_of_nonneg_right hs, add_lt_add_right hs2 _⟩

-- Theorem 3.1: the labeled estimate and its canonical order-form companion.
#check Ch3.ediv_eq_ediv_highOrderDigit
#check Ch3.ediv_eq_ediv_highOrderDigit_bounds

end Ch3
