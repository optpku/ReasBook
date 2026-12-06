/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_2_PrimeCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_6_1_LogarithmicIntegral
public import Mathlib.Data.Nat.Totient

/-!
# Conjecture 5.8.1: the GRH error bound for primes in an arithmetic progression

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.4 ("Primes in arithmetic
progressions"), Conjecture 5.22 (item label "Conjecture 5.8.1"): for `x ∈ ℝ` with `x ≥ 2`, `d ∈ ℤ`
with `d ≥ 2`, and `a ∈ ℤ` with `gcd(a, d) = 1`, the count `π(x; d, a)` of primes `p ≤ x` with
`p ≡ a (mod d)` satisfies the *unconditional-looking* but GRH-dependent bound

  `|π(x; d, a) − li(x) / φ(d)| ≤ x^{1/2} (log x + 2 log d)`.

The count `π(x; d, a)` is the concrete owner `Nat.primesInAP` of
`Ch5.Theorem_5_8_2_PrimeCount`, the logarithmic integral `li` is `Nat.logarithmicIntegral` of
`Ch5.Theorem_5_6_1_LogarithmicIntegral`, and Euler's totient `φ` is mathlib's `Nat.totient`. The
source's integers `a, d ∈ ℤ` with `d ≥ 2` and `gcd(a, d) = 1` are realized on the canonical
`ℕ`-residue surface `d : ℕ` with `2 ≤ d`, `a : ℕ` with `a.Coprime d` — the same convention as the
sibling Theorem 5.8.2 (`Nat.primesInAP_isEquivalent`); for a negative source integer `a` the class
is that of its residue modulo `d`, and `x^{1/2}` is `Real.sqrt x`.

This statement is an unproven conjecture (a consequence of the generalized Riemann hypothesis),
not a theorem of the source; its proof body is deferred.
-/

namespace Nat

@[expose] public section

/-- Conjecture 5.8.1 (Shoup, Conjecture 5.22, §5.5.4): for `x ∈ ℝ` with `x ≥ 2`, `d ≥ 2`, and `a`
coprime to `d`, the count `π(x; d, a)` of primes `p ≤ x` in the residue class `p ≡ a (mod d)`
satisfies the sharp absolute error bound
`|π(x; d, a) − li(x) / φ(d)| ≤ x^{1/2} (log x + 2 log d)`, where `li` is the logarithmic integral
and `φ` is Euler's totient. -/
def primesInAP_error_bound : Prop :=
  ∀ (x : ℝ) (d a : ℕ), 2 ≤ x → 2 ≤ d → a.Coprime d →
    |(primesInAP x d a : ℝ) - logarithmicIntegral x / (d.totient : ℝ)| ≤
      Real.sqrt x * (Real.log x + 2 * Real.log (d : ℝ))

end

end Nat
