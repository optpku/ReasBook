/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_2_PrimeCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_8_1_LeastPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_6_1_LogarithmicIntegral
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Totient

/-!
# Exercise 5.8.3 (Shoup, Exercise 5.25): the GRH bound on the least prime in a progression

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4 ("Primes in arithmetic
progressions"), Exercise 5.25 (item label "Exercise 5.8.3"): assuming Conjecture 5.22 (formalized
as `Nat.primesInAP_error_bound` in `Ch5.Conjecture_5_8_1`), there exists a constant `c` such that
for all `a, d ∈ ℤ` with `d ≥ 2` and `gcd(a, d) = 1`, the least prime `p ≡ a (mod d)` is at most
`c · φ(d)^2 · (log d)^4`.

The conditional assumption is passed as an **explicit hypothesis** mirroring the shape of
`Nat.primesInAP_error_bound` — never as an `axiom`. The least prime `p ≡ a (mod d)` is the chapter's
chosen datum `Nat.leastPrimeInAP` of `Ch5.Exercise_5_8_1_LeastPrime`, with `φ` Euler's totient
`Nat.totient` and `log` the real logarithm `Real.log`. The source's integers `a, d ∈ ℤ` are realized
on the chapter's canonical `ℕ`-residue surface (`d : ℕ` with `2 ≤ d`, `a : ℕ` with `a.Coprime d`),
as in `Ch5.Conjecture_5_8_1`; the integer-residue reading is offered as a thin companion.
-/

namespace Nat

@[expose] public section

/-- Exercise 5.8.3 (1) (Shoup, Exercise 5.25, §5.5.4): assuming Conjecture 5.22 — the error bound
`|π(x; d, a) − li(x)/φ(d)| ≤ x^{1/2} (log x + 2 log d)` supplied as the explicit hypothesis `h` —
there is a constant `c > 0` such that for every modulus `d ≥ 2` and every residue `a` coprime to
`d`, the least prime `p ≡ a (mod d)` satisfies `p ≤ c · φ(d)^2 · (log d)^4`. The bound is stated on
the canonical chosen datum `Nat.leastPrimeInAP d a`, so the source's *"the least prime
`p ≡ a (mod d)`"* is recovered through `Nat.leastPrimeInAP_spec`; the constant is the explicit
`∃ C : ℝ, 0 < C`. -/
theorem exists_leastPrimeInAP_le_const_mul_totient_sq_log_pow
    (h : ∀ x : ℝ, 2 ≤ x → ∀ d a : ℕ, 2 ≤ d → a.Coprime d →
      |(primesInAP x d a : ℝ) - logarithmicIntegral x / (d.totient : ℝ)| ≤
        Real.sqrt x * (Real.log x + 2 * Real.log (d : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ a : ℕ, a.Coprime d →
      (leastPrimeInAP d a : ℝ) ≤ C * (d.totient : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ 4 :=
  sorry

/-- Exercise 5.8.3 (2) (Shoup, Exercise 5.25, §5.5.4), integer-residue reading: assuming Conjecture
5.22 as the explicit hypothesis `h`, there is a constant `c > 0` such that for every modulus `d ≥ 2`
and every integer `a` coprime to `d`, the least prime `p ≡ a (mod d)` is at most
`c · φ(d)^2 · (log d)^4`. This restates the source's `a ∈ ℤ` wording through the chapter's
`Int.ModEq` surface, keeping the bound on `Nat.leastPrimeInAP` and its `_spec`, and is the integer
companion of `Nat.exists_leastPrimeInAP_le_const_mul_totient_sq_log_pow`. -/
theorem exists_leastPrime_zmodEq_le_const_mul_totient_sq_log_pow
    (h : ∀ x : ℝ, 2 ≤ x → ∀ d a : ℕ, 2 ≤ d → a.Coprime d →
      |(primesInAP x d a : ℝ) - logarithmicIntegral x / (d.totient : ℝ)| ≤
        Real.sqrt x * (Real.log x + 2 * Real.log (d : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ a : ℤ, IsCoprime a (d : ℤ) →
      ∃ p : ℕ, p.Prime ∧ p ≡ a [ZMOD d] ∧
        (p : ℝ) ≤ C * (d.totient : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ 4 :=
  sorry

/-- Exercise 5.8.3 (3) (Shoup, Exercise 5.25, §5.5.4), bounded-prime reading: assuming Conjecture
5.22 as the explicit hypothesis `h`, there is a constant `c > 0` such that for every modulus
`d ≥ 2` and every residue `a` coprime to `d`, some prime `p ≡ a (mod d)` satisfies
`p ≤ c · φ(d)^2 · (log d)^4`. This is the weaker existence-of-a-bounded-prime clause of the
source's claim (its converse direction, transported from the least-prime bound through
`Nat.leastPrimeInAP_spec`), offered as a companion rather than as the root owner. -/
theorem exists_prime_modEq_le_const_mul_totient_sq_log_pow
    (h : ∀ x : ℝ, 2 ≤ x → ∀ d a : ℕ, 2 ≤ d → a.Coprime d →
      |(primesInAP x d a : ℝ) - logarithmicIntegral x / (d.totient : ℝ)| ≤
        Real.sqrt x * (Real.log x + 2 * Real.log (d : ℝ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ a : ℕ, a.Coprime d →
      ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD d] ∧
        (p : ℝ) ≤ C * (d.totient : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ 4 :=
  sorry

end

end Nat
