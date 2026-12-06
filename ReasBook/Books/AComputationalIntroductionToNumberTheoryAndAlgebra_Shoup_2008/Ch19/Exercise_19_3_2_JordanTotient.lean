/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.ZMod.UnitsCyclic

/-! The signed Möbius sum for the exact degree count over a base field of
cardinality q. The legacy name jordanTotient is used by the chapter.
-/

namespace Nat

/-- The signed Möbius sum `∑ _{d ∣ k} μ d * q ^ (k / d)` underlying the Jordan
totient. It is kept in `ℤ` so that the negative Möbius values are not truncated. -/
public noncomputable def jordanTotientInt (k q : ℕ) : ℤ :=
  ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℤ) * (q : ℤ) ^ (k / d)

/-- The Jordan totient `Φ_k(q) = ∑ _{d ∣ k} μ d * q ^ (k / d)`, counting the elements
of a finite field of cardinality `q` whose minimal polynomial over the prime field has
degree `k`. The Möbius sum is evaluated in `ℤ` and only nonnegative values are used. -/
public noncomputable def jordanTotient (k q : ℕ) : ℕ :=
  (jordanTotientInt k q).toNat

/-- The Möbius sum is nonnegative, so `jordanTotient` does not truncate its value. -/
public theorem jordanTotientInt_nonneg (k q : ℕ) : 0 ≤ jordanTotientInt k q :=
  sorry

/-- Specification of the Jordan totient through the signed Möbius sum:
`Φ_k(q) = ∑ _{d ∣ k} μ d * q ^ (k / d)` as a natural number. -/
public theorem jordanTotient_spec (k q : ℕ) :
    (jordanTotient k q : ℤ) = jordanTotientInt k q :=
  sorry

/-- Unfolding formula for the Jordan totient: `Φ_k(q)` is the Möbius sum over the
divisors of `k`. -/
public theorem jordanTotient_def (k q : ℕ) :
    (jordanTotient k q : ℤ) =
      ∑ d ∈ k.divisors, (ArithmeticFunction.moebius d : ℤ) * (q : ℤ) ^ (k / d) :=
  jordanTotient_spec k q

/-- Every base-field element has degree one. -/
public theorem jordanTotient_one (q : ℕ) : jordanTotient 1 q = q := sorry

public theorem jordanTotient_zero_one : jordanTotient 0 1 = 0 := sorry

public theorem jordanTotient_le_pow {k q : ℕ} (hk : 1 ≤ k) :
    jordanTotient k q ≤ q ^ k := sorry

/-- For k>1 at least the q degree-one elements are excluded. -/
public theorem jordanTotient_le_pow_sub_of_one_lt {k q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) :
    jordanTotient k q ≤ q ^ k - q := sorry

public theorem two_mul_jordanTotient_ge_pow {k q : ℕ} (hk : 1 ≤ k) (hq : 2 ≤ q) :
    q ^ k ≤ 2 * jordanTotient k q := sorry

/-- For prime extension degree k, its only proper positive divisor is 1. -/
public theorem jordanTotient_eq_pow_sub_of_prime_degree {k q : ℕ} (hk : k.Prime) :
    jordanTotient k q = q ^ k - q := sorry

end Nat
