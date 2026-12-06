/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Int.GCD
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Remark 2.3.1: the cancellation law for congruences

The source states: for `a n : ℤ` with `n > 0`, if `gcd(a, n) = 1` and
`a * z ≡ a * z' [ZMOD n]`, then `z ≡ z' [ZMOD n]`. More generally, with
`d := gcd(a, n)`, the common factor `a` may be cancelled at the price of replacing the
modulus by `n / d`.

Translation notes:

* The reduced modulus `n / d` is the integer quotient `n / (Int.gcd a n : ℤ)`; the general
  theorem is the canonical engine `Int.ModEq.cancel_left_div_gcd`.
* The source's condition `gcd(a, n) = 1` is stated here as `IsCoprime a n`; the two are
  equivalent by `Int.isCoprime_iff_gcd_eq_one`.
* Both clauses are kept atomic, with the common factor written on the left as in the source.
-/

public section

namespace Int.ModEq

/-- Remark 2.3.1: let `a, z, z' : ℤ` and `n : ℤ` with `n > 0`. With `d := gcd(a, n)`, if
`a * z ≡ a * z' [ZMOD n]` then `a` may be cancelled after replacing the modulus by `n / d`,
i.e. `z ≡ z' [ZMOD n / (Int.gcd a n : ℤ)]`. -/
theorem mul_left_cancel_div_gcd (a z z' : ℤ) {n : ℤ} (hn : 0 < n) :
    a * z ≡ a * z' [ZMOD n] → z ≡ z' [ZMOD n / (Int.gcd a n : ℤ)] :=
  sorry

/-- Remark 2.3.1: let `a, z, z' : ℤ` and `n : ℤ` with `n > 0`, and suppose
`gcd(a, n) = 1`, expressed as `IsCoprime a n` via `Int.isCoprime_iff_gcd_eq_one`. Then
`a * z ≡ a * z' [ZMOD n]` implies `z ≡ z' [ZMOD n]`; the modulus is unchanged. -/
theorem mul_left_cancel_of_coprime (a z z' : ℤ) {n : ℤ} (hn : 0 < n) (hcop : IsCoprime a n) :
    a * z ≡ a * z' [ZMOD n] → z ≡ z' [ZMOD n] :=
  sorry

end Int.ModEq

public section

/- Canonical reuse for Remark 2.3.1: mathlib's general cancellation engine, which cancels a
left factor `c` from `c * a ≡ c * b [ZMOD m]` after replacing the modulus by `m / gcd m c`. -/
#check @Int.ModEq.cancel_left_div_gcd

/- Canonical reuse for Remark 2.3.1: the bridge between `IsCoprime a n` and the source's
condition `gcd(a, n) = 1`. -/
#check @Int.isCoprime_iff_gcd_eq_one

end
