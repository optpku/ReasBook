/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# The residue class of a prime modulo `4` and square roots of `-1`

For an odd prime `p`, the quadratic residuosity of `-1` modulo `p` is decided by the residue class
of `p` modulo `4`: because `p` is odd, either `p ≡ 1 (mod 4)` or `p ≡ 3 (mod 4)`, and `-1` is a
square modulo `p` exactly in the first case.

This module collects the reusable mathematics behind that remark:

* the residue-class dichotomy for odd numbers, `n % 2 = 1 ↔ n % 4 = 1 ∨ n % 4 = 3`;
* the canonical criterion `IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3`, with its witness form and its
  one-directional consequences;
* the residue normalization `p % 4 = 1 ↔ p % 4 ≠ 3` for odd `p`, which moves the canonical
  `p % 4 ≠ 3` criterion into the `p ≡ 1 (mod 4)` phrasing of the source.

The residue ring `Z_p` is `ZMod p` and "`-1` is a quadratic residue modulo `p`" is the predicate
`IsSquare (-1 : ZMod p)`; primality is carried by the canonical instance `[Fact p.Prime]`, which
supplies `Field (ZMod p)` to the surrounding `ZMod` API.
-/

public section

namespace Nat

/-- An odd natural number is congruent to `1` modulo `4` or to `3` modulo `4`: the residue
condition `n % 2 = 1` is equivalent to the disjunction `n % 4 = 1 ∨ n % 4 = 3`. -/
theorem odd_mod_four_eq_one_or_three {n : ℕ} : n % 2 = 1 ↔ n % 4 = 1 ∨ n % 4 = 3 :=
  sorry

end Nat

namespace ZMod

/-- For an odd natural number `p`, the congruence `p ≡ 1 (mod 4)`, written as the residue
condition `p % 4 = 1`, is equivalent to the complementary condition `p % 4 ≠ 3`. -/
theorem modFourEqOne_iff_modFourNeThree {p : ℕ} (hpodd : Odd p) : p % 4 = 1 ↔ p % 4 ≠ 3 :=
  sorry

/-- An odd prime `p` is congruent to `1` modulo `4` exactly when `-1` is a quadratic residue
modulo `p`, i.e. when `-1` is a square in `ZMod p`. -/
theorem isSquare_neg_one_iff_modFourEqOne {p : ℕ} [Fact p.Prime] (hpodd : Odd p) :
    IsSquare (-1 : ZMod p) ↔ p % 4 = 1 :=
  sorry

/-- If an odd prime `p` is congruent to `1` modulo `4`, then `-1` is a quadratic residue modulo
`p`. -/
theorem isSquare_neg_one_of_modFourEqOne {p : ℕ} [Fact p.Prime] (hpodd : Odd p) (hp4 : p % 4 = 1) :
    IsSquare (-1 : ZMod p) :=
  sorry

/-- If `-1` is a quadratic residue modulo an odd prime `p`, then `p` is congruent to `1` modulo
`4`. -/
theorem modFourEqOne_of_isSquare_neg_one {p : ℕ} [Fact p.Prime] (hpodd : Odd p)
    (h : IsSquare (-1 : ZMod p)) : p % 4 = 1 :=
  sorry

/-- Square roots of `-1` modulo `p` exist as soon as `p` is congruent to `1` modulo `4`: there is
an explicit `y : ZMod p` with `y ^ 2 = -1`. -/
theorem exists_sq_eq_neg_one_of_modFourEqOne {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) :
    ∃ y : ZMod p, y ^ 2 = -1 :=
  sorry

end ZMod

end
