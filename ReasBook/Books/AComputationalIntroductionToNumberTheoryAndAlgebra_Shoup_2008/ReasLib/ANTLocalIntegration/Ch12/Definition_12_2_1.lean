/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Definition 12.2.1 (Shoup, §12.2 "The Jacobi symbol")

For positive odd `n` with odd prime factorization `n = q₁ ⋯ qₖ`, the Jacobi symbol
`J(a | n) := (a | q₁) ⋯ (a | qₖ)` is the product of the Legendre symbols of the prime
factors. Mathlib's total function `jacobiSym : ℤ → ℕ → ℤ` is exactly this product, taken over
`Nat.primeFactorsList` with multiplicity. The source's remaining clauses are the normalization
`J(a | 1) = 1`, the range `{0, ±1}`, and the vanishing criterion `J(a | n) = 0 ↔ gcd(a, n) > 1`
for positive odd `n` (mathlib's nonzero-modulus generality is noted separately); these are
canonical mathlib facts, recorded below as `#check` blocks or thin source-setup bridges.
-/

open NumberTheorySymbols

@[expose] public section

namespace Ch12

/-- `Definition 12.2.1`: for explicit odd primes `q₁, …, qₖ` (not necessarily distinct) and
`n = q₁ ⋯ qₖ`, the Jacobi symbol `J(a | n)` is the product of the Legendre symbols
`(a | qᵢ)`. Hypothesis `hprime` records that each `qᵢ` is prime and `hodd` that each is odd,
matching the source's setup of a positive odd `n = qs.prod`. -/
theorem jacobiSym_eq_prod_legendreSym (a : ℤ) (qs : List ℕ)
    (hprime : ∀ q ∈ qs, q.Prime) (hodd : ∀ q ∈ qs, q ≠ 2) :
    jacobiSym a qs.prod = (qs.attach.map fun q ↦ @legendreSym q.1 ⟨hprime q.1 q.2⟩ a).prod := sorry

/- `Definition 12.2.1`: the normalization `J(a | 1) = 1` for every `a : ℤ`, as stated in
mathlib; the source's `n = 1` case of the empty prime factorization. -/
#check @jacobiSym.one_right

/- `Definition 12.2.1`: the Jacobi symbol takes values in `{0, ±1}`, as stated in mathlib. -/
#check @jacobiSym.trichotomy

/-- `Definition 12.2.1`: for positive odd `n`, `J(a | n) = 0` if and only if
`gcd(a, n) > 1`. -/
theorem jacobiSym_eq_zero_iff {a : ℤ} {n : ℕ} (hpos : 0 < n) (hodd : Odd n) :
    jacobiSym a n = 0 ↔ 1 < a.gcd (n : ℤ) := sorry

/- `Definition 12.2.1`: the stronger mathlib vanishing criterion, valid for every nonzero
modulus `n` (including even `n`): `J(a | n) = 0 ↔ a.gcd n ≠ 1`. The source's positive odd
clause is recorded by `jacobiSym_eq_zero_iff`. -/
#check @jacobiSym.eq_zero_iff_not_coprime

end Ch12
