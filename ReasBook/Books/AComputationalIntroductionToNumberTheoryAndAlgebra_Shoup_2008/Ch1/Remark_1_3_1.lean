/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Prime.Basic

/-!
# Remark 1.3.1

For non-zero integers `a`, `b`, the `p`-adic valuation `ν_p` (the exponent of the prime `p` in the
prime factorization of `a`) satisfies

- `ν_p (a * b) = ν_p a + ν_p b` for every prime `p`  (1.3),
- `a ∣ b ↔ ν_p a ≤ ν_p b` for every prime `p`  (1.4),

and consequently `gcd(a, b) = ∏_p p ^ min (ν_p a) (ν_p b)`, the finite product over the primes `p`
for which the minimum exponent is positive.

The book's `ν_p` on non-zero integers is mathlib's `padicValInt p : ℤ → ℕ`, and the finite product
over primes is rendered as a product over the support of the factorization meet
`a.natAbs.factorization ⊓ b.natAbs.factorization`. The ℕ-valued identities underlying the three
clauses are mathlib's `padicValInt.mul`, `Nat.factorization_le_iff_dvd`, and
`Nat.factorization_gcd` together with `Nat.prod_factorization_pow_eq_self`; the dictionary between
`ν_p` and factorization exponents is `Nat.factorization_def`.
-/

public section

namespace Int

/-- Remark 1.3.1 (1): for a prime `p` and non-zero integers `a`, `b`, the `p`-adic valuation is
additive: `ν_p (a * b) = ν_p a + ν_p b`. -/
theorem padicValInt_mul {p : ℕ} (hp : p.Prime) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValInt p (a * b) = padicValInt p a + padicValInt p b := sorry

/-- Remark 1.3.1 (2): for non-zero integers `a`, `b`, divisibility `a ∣ b` is equivalent to
`ν_p a ≤ ν_p b` holding for every prime `p`. -/
theorem dvd_iff_forall_padicValInt_le {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ∣ b ↔ ∀ p : ℕ, p.Prime → padicValInt p a ≤ padicValInt p b := sorry

/-- Remark 1.3.1 (3): for non-zero integers `a`, `b`, the (non-negative) greatest common divisor
`Int.gcd a b` equals the finite product `∏ p, p ^ min (ν_p a) (ν_p b)` over the primes `p` that
divide both `a` and `b`, the support of `a.natAbs.factorization ⊓ b.natAbs.factorization`. -/
theorem gcd_eq_prod_padicValInt_min {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Int.gcd a b =
      ∏ p ∈ (a.natAbs.factorization ⊓ b.natAbs.factorization).support,
        p ^ min (padicValInt p a) (padicValInt p b) := sorry

/-- Bridge exposing the exponent dictionary behind the three clauses: for a prime `p` and a non-zero
integer `a`, the `p`-adic valuation `ν_p a` is the exponent of `p` in the factorization of
`a.natAbs`. This transports between the `padicValInt` owner and the `Nat.factorization` meet used in
clause (3). -/
theorem padicValInt_eq_factorization {p : ℕ} (hp : p.Prime) {a : ℤ} (ha : a ≠ 0) :
    padicValInt p a = a.natAbs.factorization p := sorry

/-- Finsupp normal form of clause (3): for non-zero integers `a`, `b`, the greatest common divisor
`Int.gcd a b` is the `Finsupp.prod` of the pointwise meet of the factorizations of `a.natAbs` and
`b.natAbs`, i.e. the product of `p ^ min (ν_p a) (ν_p b)` in exponent form. -/
theorem gcd_eq_factorization_inf_prod {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Int.gcd a b = (a.natAbs.factorization ⊓ b.natAbs.factorization).prod (· ^ ·) := sorry

end Int

namespace Nat

/-- Natural-number counterpart of Remark 1.3.1 (2): for non-zero `a`, `b`, divisibility `a ∣ b` is
equivalent to `ν_p a ≤ ν_p b` for every prime `p`. This is the layer on which
`Nat.factorization_le_iff_dvd` applies directly. -/
theorem dvd_iff_forall_padicValNat_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ∣ b ↔ ∀ p : ℕ, p.Prime → padicValNat p a ≤ padicValNat p b := sorry

/-- Natural-number counterpart of Remark 1.3.1 (3): for non-zero `a`, `b`, the greatest common
divisor `Nat.gcd a b` is the `Finsupp.prod` of the pointwise meet of the factorizations, i.e. the
product of `p ^ min (ν_p a) (ν_p b)` in the canonical exponent representation. -/
theorem gcd_eq_prod_factorization_inf {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    Nat.gcd a b = (a.factorization ⊓ b.factorization).prod (· ^ ·) := sorry

end Nat

end

-- Canonical mathlib facts behind the statement: additivity of `ν_p` on `ℤ` and `ℕ`, the
-- exponent-divisibility criterion and the `natAbs`/factorization dictionary, the meet form of the
-- gcd, and the `Finsupp` product reconstruction of a non-zero natural number.
#check padicValInt.mul
#check padicValNat.mul
#check padicValInt_dvd_iff
#check Nat.factorization_le_iff_dvd
#check Nat.factorization_def
#check Nat.factorization_gcd
#check Nat.prod_factorization_pow_eq_self
#check Int.gcd_def
