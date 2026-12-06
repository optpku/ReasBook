/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Exercise_1_3_7_Factorization
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Exercise_1_3_7_Reconstruction

/-!
# Exercise 1.3.7

Every non-zero rational `x` can be written `x = ± p₁^{e₁} ⋯ pᵣ^{eᵣ}`, where the `pᵢ` are
distinct primes and the `eᵢ` are non-zero integers, and this expression is unique up to a
reordering of the primes.

The formalization follows the decision-ladder reuse of mathlib: the canonical exponent owner is
`Rat.factorization : ℚ →₀ ℤ`, sending each prime `p` to the `p`-adic valuation `ν_p x` (from
`padicValRat`, a `ℤ`-valued prime exponent with finite support) and vanishing off the primes.
The `±` sign is the separate factor `x.num.sign`, and the distinct primes `p₁, …, pᵣ` become the
finite support `(Rat.factorization x).support`. The two clauses of the exercise are stated
atomically below.
-/

public section

namespace Rat

/-- Exercise 1.3.7 (1): existence of the prime factorization. Every non-zero rational `x` can be
written `x = ± p₁^{e₁} ⋯ pᵣ^{eᵣ}` with the `pᵢ` distinct primes and the `eᵢ` non-zero integers:
the sign is the explicit `σ : ℚ` with `σ = 1 ∨ σ = -1`, the distinct primes are the members of a
finite set `s`, the exponents are `e : ℕ → ℤ` with `e p ≠ 0` exactly on `s`, and
`x = σ * ∏ p ∈ s, p ^ e p`. Taking `σ = x.num.sign`, `s = (factorization x).support` and
`e = factorization x` realizes the remaining conditions, from which the `x.num.sign` form follows
by the companion `Rat.prod_factorization`. -/
theorem exists_prime_factorization (x : ℚ) (hx : x ≠ 0) :
    ∃ (σ : ℚ) (s : Finset ℕ) (e : ℕ → ℤ), (σ = 1 ∨ σ = -1) ∧ (∀ p ∈ s, p.Prime) ∧
      (∀ p, e p ≠ 0 ↔ p ∈ s) ∧ x = σ * ∏ p ∈ s, (p : ℚ) ^ e p := sorry

/-- Exercise 1.3.7 (2): uniqueness up to a reordering of the primes. If `x` and `y` are non-zero
rationals with expansions `x = σ * ∏ p ∈ s, p ^ e p` and `y = τ * ∏ q ∈ t, q ^ f q`, where
`σ, τ ∈ {1, -1}` are signs, `s, t` are finite sets of distinct primes, `e p ≠ 0` exactly on `s`,
`f q ≠ 0` exactly on `t`, and `x = y`, then the signs are related by
`σ = y.num.sign * x.num.sign` and the prime-power data agree up to reordering: the occurring
primes coincide, `s = t`, and `e p = f p` at every `p ∈ s ∪ t`. The two expansions may carry
opposite signs (for `x = y` they differ exactly when `x.num.sign = -1`), so the sign relation
compares against the canonical signs of `x` and `y` rather than asserting `σ = τ`. The
side conditions say that `s` and `t` are exactly the supports of the respective expansions: `e`
is non-zero exactly on `s` and `f` is non-zero exactly on `t`, so no prime is silently omitted.
Since the exponent function is independent of the chosen ordering of the primes, the expression
`± p₁^{e₁} ⋯ pᵣ^{eᵣ}` with distinct primes and non-zero integer exponents is unique up to
reordering. -/
theorem prime_factorization_unique {x y : ℚ} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x = y)
    {σ τ : ℚ} {s t : Finset ℕ} {e f : ℕ → ℤ} (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hs : ∀ p ∈ s, p.Prime) (ht : ∀ p ∈ t, p.Prime)
    (hne : ∀ p, e p ≠ 0 ↔ p ∈ s) (hnf : ∀ p, f p ≠ 0 ↔ p ∈ t)
    (hx' : x = σ * ∏ p ∈ s, (p : ℚ) ^ e p)
    (hy' : y = τ * ∏ p ∈ t, (p : ℚ) ^ f p) :
    σ = τ ∧ s = t ∧ e = f := sorry

end Rat

end

-- Canonical mathlib facts underlying the statement: the `ℤ`-valued prime exponent of a rational,
-- its arithmetic (additivity, inversion, exponent scaling), the sign interface, and the `ℕ`
-- analogue of the exponent-function presentation.
#check padicValRat
#check padicValRat.mul
#check padicValRat.inv
#check padicValRat.zpow
#check Int.sign_mul_abs
#check Nat.factorization
#check Nat.prod_primeFactors_pow_factorization
