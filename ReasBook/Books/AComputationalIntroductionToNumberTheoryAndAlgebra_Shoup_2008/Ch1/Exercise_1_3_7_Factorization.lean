/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Rat.Lemmas

/-!
# Rational prime factorization (Exponent owner)

The exponent function of a rational number: for a non-zero `q : ℚ`, `Rat.factorization q` is the
finitely supported family `ℕ →₀ ℤ` sending the prime `p` to the exponent `ν_p q`
(`padicValRat`). Negative exponents record primes occurring in the reduced denominator, and the
sign of `q` is kept as the separate factor `q.num.sign`, so that
`q = q.num.sign * ∏ p, p ^ (factorization q) p`.

The two statements of Exercise 1.3.7 (existence/reconstruction and uniqueness up to reordering)
are in `Ch1/Exercise_1_3_7.lean`; this module owns the reusable exponent data and its bridge to
the canonical `padicValRat` valuation.
-/

public section

namespace Rat

/-- The exponent function of a rational `q`, as a finitely supported function `ℕ →₀ ℤ`: it sends
the prime `p` to the `p`-adic valuation `ν_p q` of `q` and is `0` at the non-primes. Its support
is exactly the finite set of primes occurring in the reduced numerator or denominator of `q`, and
the values are the signed exponents of the factorization
`q = q.num.sign * ∏ p, p ^ (factorization q) p`. This is concrete data, built from `Rat.num`,
`Rat.den` and `Nat.factorization`; the sign of `q` is deliberately not folded in, so the source's
`±` factor stays explicit. -/
noncomputable def factorization (q : ℚ) : ℕ →₀ ℤ :=
  q.num.natAbs.factorization.mapRange (fun n : ℕ => (n : ℤ)) (by simp) -
    q.den.factorization.mapRange (fun n : ℕ => (n : ℤ)) (by simp)

/-- On a prime `p`, the exponent function of `q` is the `p`-adic valuation `ν_p q` of `q`; this
is the defining bridge from `Rat.factorization` to the canonical `padicValRat`. -/
theorem factorization_apply {q : ℚ} {p : ℕ} (hp : p.Prime) :
    factorization q p = padicValRat p q := by
  sorry

/-- The exponent function of `q` vanishes at a non-prime; equivalently, the support of
`Rat.factorization q` is a set of primes. -/
theorem factorization_eq_zero_of_not_prime {q : ℚ} {p : ℕ} (hp : ¬ p.Prime) :
    factorization q p = 0 := by
  sorry

/-- The support of `Rat.factorization q` consists of primes: the exponent function is non-zero at
`p` only when `p` is prime. -/
theorem prime_of_mem_support {q : ℚ} {p : ℕ} (hp : p ∈ (factorization q).support) :
    p.Prime := by
  sorry

/-- Exponents are additive under multiplication of non-zero rationals:
`ν_p (q * r) = ν_p q + ν_p r` in the exponent-function form, the map property used to transport
factorization data along products of rationals. -/
theorem factorization_mul {q r : ℚ} (hq : q ≠ 0) (hr : r ≠ 0) :
    factorization (q * r) = factorization q + factorization r := by
  sorry

/-- Exponents change sign under inversion of a non-zero rational: `ν_p (q⁻¹) = -ν_p q` in the
exponent-function form. -/
theorem factorization_inv {q : ℚ} (hq : q ≠ 0) :
    factorization q⁻¹ = -factorization q := by
  sorry

end Rat

end
