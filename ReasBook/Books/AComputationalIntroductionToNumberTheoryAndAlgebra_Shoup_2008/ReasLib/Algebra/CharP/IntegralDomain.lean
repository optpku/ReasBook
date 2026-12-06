/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Data.Int.Cast.Lemmas

/-!
# Characteristic and vanishing integer multiples in an integral domain

Let `D` be an integral domain with characteristic `p`, so that the canonical class instance
`CharP D p` holds and `CharP.intCast_eq_zero_iff` describes when an integer cast into `D`
vanishes. Because `D` has no zero divisors, a product `(m : D) * a` of an integer cast of `m`
with an element `a : D` can only vanish in the two transparent ways: either the integer `m` is a
multiple of the characteristic, `(p : ℤ) ∣ m`, or the second factor itself is zero, `a = 0`.

This module records that product-vanishing criterion. The vanishing condition on `(m : D)` is
governed by `CharP.intCast_eq_zero_iff`, and the integral-domain step is the no-zero-divisor
property of `IsDomain`.
-/

@[expose] public section

universe u

namespace CharP

/-- Criterion for a product of an integer cast with an element to vanish in an integral domain:
for an integral domain `D` of characteristic `p`, an integer `m`, and `a : D`, the product
`(m : D) * a` is zero if and only if `m` is a multiple of the characteristic, `(p : ℤ) ∣ m`, or
`a = 0`. -/
theorem mul_eq_zero_iff_char_dvd_or_eq_zero {D : Type u} [CommRing D] [IsDomain D] (m : ℤ)
    (p : ℕ) [CharP D p] (a : D) : (m : D) * a = 0 ↔ (p : ℤ) ∣ m ∨ a = 0 :=
  sorry

/-- The characteristic of an integral domain is either zero or a prime: for a commutative ring `R`
with no zero divisors, the canonical ring characteristic `ringChar R` is `0` or a natural prime. -/
theorem ringChar_eq_zero_or_prime (R : Type u) [CommRing R] [IsDomain R] :
    ringChar R = 0 ∨ (ringChar R).Prime :=
  by
    exact (CharP.char_is_prime_or_zero R (ringChar R)).symm

end CharP

end
