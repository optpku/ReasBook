/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient

/-!
# Euler's phi function at a prime power

For a prime `p` and a positive integer exponent `e`, Euler's phi function at the prime power
`p ^ e` satisfies `φ(p ^ e) = p ^ (e - 1) * (p - 1)`.

The translation is `φ ↦ Nat.totient` and, keeping the source's "positive integer `e`" explicit,
`e ↦ n : ℕ` with the side condition `0 < n`; the prime hypothesis `p.Prime` is kept verbatim.

The canonical owner of this identity is the mathlib theorem

`Nat.totient_prime_pow {p : ℕ} (hp : p.Prime) {n : ℕ} (hn : 0 < n) :
    φ (p ^ n) = p ^ (n - 1) * (p - 1)`,

whose hypotheses and conclusion match the source verbatim; no item-local declaration is needed.
The `n + 1` exponent form `Nat.totient_prime_pow_succ` packages the positivity of the exponent into
the statement.
-/

public section

/- Theorem 2.6.2: let p be prime and e a positive integer; then
φ(p ^ e) = p ^ (e - 1) * (p - 1). -/
#check (Nat.totient_prime_pow : ∀ {p : ℕ}, p.Prime → ∀ {n : ℕ}, 0 < n →
  (p ^ n).totient = p ^ (n - 1) * (p - 1))

#check (Nat.totient_prime_pow_succ : ∀ {p : ℕ}, p.Prime → ∀ {n : ℕ},
  (p ^ (n + 1)).totient = p ^ n * (p - 1))

end
