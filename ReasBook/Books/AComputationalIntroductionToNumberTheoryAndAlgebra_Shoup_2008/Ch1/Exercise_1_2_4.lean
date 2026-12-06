/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Exercise 1.2.4: a product of relatively prime divisors divides `n`

Let `n` be an integer. If `a, b` are relatively prime integers, each of which divides `n`, then the
product `a * b` divides `n`. In §1.2 "relatively prime" means `Int.gcd a b = 1`.

The reusable mathematical owner of this fact already exists in mathlib as `IsCoprime.mul_dvd`
(`x * y ∣ z` from `IsCoprime x y`, `x ∣ z`, `y ∣ z` over any commutative semiring). This item
therefore needs no new owner: it records the source-faithful `ℤ` statement against the canonical
`IsCoprime`, together with the gcd-hypothesis restatement matching the source's literal wording.
-/

public section

namespace Int

/-- Exercise 1.2.4 (1). If `a` and `b` are relatively prime integers, each of which divides `n`,
then their product `a * b` divides `n`. The source's "relatively prime" is captured by the canonical
predicate `IsCoprime a b`, which for integers is equivalent to the §1.2 spelling
`Int.gcd a b = 1` via `Int.isCoprime_iff_gcd_eq_one`; the divisibility hypotheses and conclusion
are the source's `a ∣ n`, `b ∣ n`, `a * b ∣ n`. This is the source assertion with the ambient
domain fixed to `ℤ`. -/
theorem mul_dvd_of_isCoprime_of_dvd {a b n : ℤ} (hab : IsCoprime a b) (ha : a ∣ n)
    (hb : b ∣ n) : a * b ∣ n := IsCoprime.mul_dvd hab ha hb

/-- Exercise 1.2.4 (2), in the gcd form of the source. If `Int.gcd a b = 1` and each of `a`, `b`
divides `n`, then `a * b ∣ n`. This is the source-faithful restatement of
`Int.mul_dvd_of_isCoprime_of_dvd` with the source's literal "relatively prime" hypothesis
`Int.gcd a b = 1`, bridged through `Int.isCoprime_iff_gcd_eq_one`. -/
theorem mul_dvd_of_gcd_eq_one_of_dvd {a b n : ℤ} (hab : Int.gcd a b = 1) (ha : a ∣ n)
    (hb : b ∣ n) : a * b ∣ n := (Int.isCoprime_iff_gcd_eq_one.mpr hab).mul_dvd ha hb

end Int
