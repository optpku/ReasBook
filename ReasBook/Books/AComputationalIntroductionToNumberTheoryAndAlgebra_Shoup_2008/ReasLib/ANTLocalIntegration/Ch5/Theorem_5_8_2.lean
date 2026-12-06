/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_2_PrimeCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_8_2
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Theorem 5.8.2: the prime counting function in an arithmetic progression

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4 ("Primes in arithmetic
progressions"), Theorem 5.21: for `a, d ∈ ℤ` with `d > 0` and `gcd(a, d) = 1`, the count
`π(x; d, a)` of primes `p ≤ x` with `p ≡ a (mod d)` satisfies
`π(x; d, a) ∼ x / (φ(d) log x)` as `x → ∞`.

The concrete count `π(x; d, a)` is owned by `Nat.primesInAP` in
`Ch5.Theorem_5_8_2_PrimeCount`; this file states the source's asymptotic over it, using mathlib's
canonical owners: the asymptotic equivalence `Asymptotics.IsEquivalent` with its scoped notation
`~[atTop]`, Euler's totient `Nat.totient` with its scoped notation `φ`, and Dirichlet's infinitude
of primes in a residue class `Nat.infinite_setOf_prime_and_modEq`, which guarantees the count is
not eventually zero. The label "Theorem 5.8.2" is preserved verbatim from the item metadata even
though the source heading reads "Theorem 5.21".

The source's integers `a, d ∈ ℤ` with `d > 0` and `gcd(a, d) = 1` are realized on the canonical
`ℕ`-residue surface: `d : ℕ` with `0 < d`, and `a : ℕ` the residue with `a.Coprime d`. This matches
mathlib's `Nat.infinite_setOf_prime_and_modEq {q a : ℕ}`; for a negative source integer `a` the
class is that of its residue modulo `d`.
-/

-- Theorem 5.8.2 / Theorem 5.21: the reused canonical owners of the asymptotic, of φ(d), and of
-- Dirichlet's infinitude of primes in a residue class (the non-vacuity guard for the count).
#check Asymptotics.IsEquivalent
#check Nat.totient
#check Nat.infinite_setOf_prime_and_modEq

namespace Nat

@[expose] public section

open Filter
open scoped Asymptotics

/-- Theorem 5.8.2 (Shoup, Theorem 5.21, §5.5.4): for `d > 0` and `a` coprime to `d`, the count
`π(x; d, a)` of primes `p ≤ x` in the residue class `p ≡ a (mod d)` is asymptotically equivalent to
`x / (φ(d) log x)` as `x → ∞`, that is
`π(x; d, a) ∼ x / (φ(d) log x)`. The count is `Nat.primesInAP x d a`; the asymptotic equivalence
`~[atTop]` is mathlib's `Asymptotics.IsEquivalent` and `φ` is `Nat.totient`. -/
theorem primesInAP_isEquivalent {d : ℕ} (hd : 0 < d) {a : ℕ} (ha : a.Coprime d) :
    (fun x : ℝ ↦ (primesInAP x d a : ℝ)) ~[atTop]
      (fun x : ℝ ↦ x / ((d.totient : ℝ) * Real.log x)) :=
  sorry

theorem primesInAPZModEq_isEquivalent {d : ℕ} (hd : 0 < d) {a : ℤ}
    (ha : IsCoprime a (d : ℤ)) :
    (fun x : ℝ ↦ (primesInAPZModEq x d hd a : ℝ)) ~[atTop]
      (fun x : ℝ ↦ x / ((d.totient : ℝ) * Real.log x)) := by
  sorry

end

end Nat
