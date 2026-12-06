/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.EuclideanDomain.Basic
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Algebra.EuclideanDomain.Int
public import Mathlib.Data.Int.GCD
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_1_1_EuclidRecurrence

/-!
# Exercise 4.1.2 (source §4.1): the divisibility observation behind one Euclid step

Source (Shoup, §4.1, the passage preceding Theorem 4.1): for `a ≥ b ≥ 0`, if `b = 0` then
`gcd(a, 0) = a`; otherwise `b > 0` and, with the integer quotient `q = ⌊a / b⌋` and the
remainder `r = a mod b ∈ [0, b)`, the identity `a = b q + r` shows that an integer `d` divides
both `b` and `r` iff it divides both `a` and `b`. Hence `gcd(a, b) = gcd(b, r)`, which turns
one division step into the smaller gcd problem `gcd(b, a mod b)`.

The common-divisor step and the gcd reduction are stated over `ℕ`, and the division data is
exposed through the chapter's `Nat.euclidQuotient`/`Nat.euclidRemainder`, i.e. the source's
explicit quotient `q = ⌊a / b⌋` and remainder `r = a mod b ∈ [0, b)` from `a = b q + r`. The
`b = 0` base case is stated over the source's nonnegative integers with `Int.gcd`.
-/

@[expose] public section

namespace Exercise_4_1_2

/-- Exercise 4.1.2 (1): the base case `b = 0` of the Euclidean step, where there is nothing to
do: for a nonnegative integer `a`, `gcd(a, 0) = a`. -/
theorem gcd_zero_right_of_nonneg (a : ℤ) (ha : 0 ≤ a) : Int.gcd a 0 = a :=
  sorry

/-- Exercise 4.1.2 (2): the division-with-remainder identity `a = b q + r` of one Euclidean step
with `q = ⌊a / b⌋` and `r = a mod b`, via `Nat.euclidQuotient a b = a / b` and
`Nat.euclidRemainder a b = a % b`. -/
theorem euclidStep_eq (a b : ℕ) :
    b * Nat.euclidQuotient a b + Nat.euclidRemainder a b = a :=
  sorry

/-- Exercise 4.1.2 (3): the common-divisor observation for the source's explicit remainder. For
`0 < b` and `r = Nat.euclidRemainder a b = a mod b` (the remainder of the division data
`Nat.euclidQuotient a b` and `Nat.euclidRemainder a b`, with `r < b` by
`Nat.euclidRemainder_lt`), a natural number `d` divides both `a` and `b` iff it divides both `b`
and `r`. -/
theorem euclidStep_divisibility (a b d : ℕ) (hb : 0 < b) :
    (d ∣ a ∧ d ∣ b) ↔ (d ∣ b ∧ d ∣ Nat.euclidRemainder a b) :=
  sorry

/-- Exercise 4.1.2 (4): the gcd reduction of the basic Euclidean algorithm. For `0 < b`,
`gcd(a, b) = gcd(b, a % b)`, so one division step reduces `gcd(a, b)` to the smaller
`gcd(b, r)` with `r = a mod b`; this is `Nat.gcd_eq_gcd_rem` with the source's argument order. -/
theorem gcd_eq_gcd_mod (a b : ℕ) (hb : 0 < b) : Nat.gcd a b = Nat.gcd b (a % b) :=
  sorry

end Exercise_4_1_2
end
