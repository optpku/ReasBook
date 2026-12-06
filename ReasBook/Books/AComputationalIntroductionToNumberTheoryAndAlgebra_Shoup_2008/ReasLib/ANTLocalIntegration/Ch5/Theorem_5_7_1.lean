/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_7_1_MertensConstants
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_7_1_NthPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_7_1_PrimeSums
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import Mathlib.NumberTheory.Chebyshev

/-!
# Theorem 5.7.1: explicit estimates for `π`, `pₙ`, `ϑ`, `∑ 1/p`, and `∏ (1 - 1/p)`

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.3 ("Explicit estimates"),
Theorem 5.19, preserved here under its item label "Theorem 5.7.1". The source states five
conjecturally-unconditional explicit two-sided bounds:

(i) `x / log x · (1 + 1/(2 log x)) < π(x) < x / log x · (1 + 3/(2 log x))` for `x ≥ 59`;
(ii) `n (log n + log log n - 3/2) < pₙ < n (log n + log log n - 1/2)` for `n ≥ 20`;
(iii) `x (1 - 1/(2 log x)) < θ(x) < x (1 + 1/(2 log x))` for `x ≥ 563`;
(iv) `log log x + A - 1/(2 (log x)²) < ∑_{p ≤ x} 1/p < log log x + A + 1/(2 (log x)²)` for
`x ≥ 286`, where `A ≈ 0.261497212847643`;
(v) `B₁ / log x · (1 - 1/(2 (log x)²)) < ∏_{p ≤ x} (1 - 1/p)
< B₁ / log x · (1 + 1/(2 (log x)²))`
for `x ≥ 285`, where `B₁ ≈ 0.561459483566885`.

Every object in these inequalities has a canonical owner already: `π` is the chapter's
real-indexed prime count `Nat.primeCountingReal`, `pₙ` is the `n`th prime
`Nat.nthPrimeOneIndexed n` (mathlib's `Nat.nth` is zero-indexed, while the source is
1-indexed, so the foundation module `Ch5.Theorem_5_7_1_NthPrime` shifts the index by one),
`θ` is `Chebyshev.theta`, `∑_{p ≤ x} 1/p` and `∏_{p ≤ x} (1 - 1/p)` are
`Nat.sumPrimeReciprocals` and `Nat.prodOneSubPrimeReciprocal`,
and `log` is `Real.log`. Mathlib
owns neither numeric constant, so the source's `A` and `B₁` are the fixed limit owners
`Nat.mertensConstantA` and `Nat.mertensConstantB₁` of `Ch5.Theorem_5_7_1_MertensConstants`;
their printed decimals in the source are approximate notation only and are not restated.

Each of the five clauses is stated separately, labelled `Theorem 5.7.1 (1)` through
`Theorem 5.7.1 (5)`, with each two-sided bound kept as one `< ∧ <` statement so the atomic source
clause is not
fragmented. The label "Theorem 5.7.1" is preserved verbatim from the item metadata even though the
source heading reads "Theorem 5.19".
-/

-- Theorem 5.7.1: the reused canonical owners of the five clauses (real-indexed prime count, `n`th
-- prime, Chebyshev's `θ`, and the two prime sum/product functions), plus the limit owners of the
-- source constants `A` and `B₁`.
#check Nat.primeCountingReal
#check Nat.nth Nat.Prime
#check Chebyshev.theta
#check Nat.sumPrimeReciprocals
#check Nat.prodOneSubPrimeReciprocal
#check Nat.mertensConstantA
#check Nat.mertensConstantB₁

@[expose] public section

open scoped Chebyshev

namespace Nat

/-- Theorem 5.7.1 (1): for every real `x ≥ 59`,
`x / log x · (1 + 1/(2 log x)) < π(x) < x / log x · (1 + 3/(2 log x))`, the source's explicit
two-sided estimate for the prime counting function `π(x) = Nat.primeCountingReal x`. -/
theorem primeCountingReal_explicit_bounds (x : ℝ) (hx : 59 ≤ x) :
    x / Real.log x * (1 + 1 / (2 * Real.log x)) < (primeCountingReal x : ℝ) ∧
      (primeCountingReal x : ℝ) < x / Real.log x * (1 + 3 / (2 * Real.log x)) :=
  sorry

/-- Theorem 5.7.1 (2): for every integer `n ≥ 20`,
`n (log n + log log n - 3/2) < pₙ < n (log n + log log n - 1/2)`, the source's explicit two-sided
estimate for the `n`th prime `pₙ = Nat.nthPrimeOneIndexed n`, using the source's 1-indexing for
the prime sequence. -/
theorem nthPrimeOneIndexed_explicit_bounds (n : ℕ) (hn : 20 ≤ n) :
    (n : ℝ) * (Real.log n + Real.log (Real.log n) - 3 / 2) < (nthPrimeOneIndexed n : ℝ) ∧
      (nthPrimeOneIndexed n : ℝ) <
        (n : ℝ) * (Real.log n + Real.log (Real.log n) - 1 / 2) :=
  sorry

/-- Theorem 5.7.1 (4): for every real `x ≥ 286`, the reciprocal-prime sum satisfies
`log log x + A - 1/(2 (log x)²) < ∑_{p ≤ x} 1/p < log log x + A + 1/(2 (log x)²)` with
`A = Nat.mertensConstantA`, the fixed Meissel–Mertens constant printed in the source as
`A ≈ 0.261497212847643`. -/
theorem sumPrimeReciprocals_explicit_bounds (x : ℝ) (hx : 286 ≤ x) :
    Real.log (Real.log x) + mertensConstantA - 1 / (2 * (Real.log x) ^ 2) <
        sumPrimeReciprocals x ∧
      sumPrimeReciprocals x <
        Real.log (Real.log x) + mertensConstantA + 1 / (2 * (Real.log x) ^ 2) :=
  sorry

/-- Theorem 5.7.1 (5): for every real `x ≥ 285`, the Euler-type product satisfies
`B₁ / log x · (1 - 1/(2 (log x)²)) < ∏_{p ≤ x} (1 - 1/p)
< B₁ / log x · (1 + 1/(2 (log x)²))` with `B₁ = Nat.mertensConstantB₁`, the fixed Mertens
constant printed in the source as `B₁ ≈ 0.561459483566885`. -/
theorem prodOneSubPrimeReciprocal_explicit_bounds (x : ℝ) (hx : 285 ≤ x) :
    mertensConstantB₁ / Real.log x * (1 - 1 / (2 * (Real.log x) ^ 2)) <
        prodOneSubPrimeReciprocal x ∧
      prodOneSubPrimeReciprocal x <
        mertensConstantB₁ / Real.log x * (1 + 1 / (2 * (Real.log x) ^ 2)) :=
  sorry

end Nat

namespace Chebyshev

/-- Theorem 5.7.1 (3): for every real `x ≥ 563`,
`x (1 - 1/(2 log x)) < ϑ(x) < x (1 + 1/(2 log x))`, the source's explicit two-sided estimate for
Chebyshev's function `ϑ(x) = Chebyshev.theta x`. -/
theorem theta_explicit_bounds (x : ℝ) (hx : 563 ≤ x) :
    x * (1 - 1 / (2 * Real.log x)) < theta x ∧
      theta x < x * (1 + 1 / (2 * Real.log x)) :=
  sorry

end Chebyshev
