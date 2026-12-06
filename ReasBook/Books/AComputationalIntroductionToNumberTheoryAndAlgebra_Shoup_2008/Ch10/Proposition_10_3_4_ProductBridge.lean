/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_3_9
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Theorem_10_3_2_PrimeProduct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_3_4

/-!
# Product bridges for the rough probability estimate (Proposition 10.3.4)

The heuristic product `∏_{p ≤ s} (1 - 1/p)` of (10.8) is the owner `Ch10.sievePrediction`, the
real-cutoff Euler product is `Ch10.primeProduct`, and Mertens' theorem (Theorem 5.3.4) is stated
for `Nat.prodOneSubPrimeReciprocal`. At a natural cutoff these three products agree, and the
(10.8) owner is nonnegative. These facts are independent of the (10.9) asymptotic and are
provided here so that later estimates can import them directly.
-/

@[expose] public section

namespace Ch10

/-- The heuristic product of (10.8) is nonnegative, since it is a finite product of the factors
`1 - 1/p ∈ [0, 1]` over primes `p`. -/
theorem sievePrediction_nonneg (s : ℕ) : 0 ≤ sievePrediction s :=
  sorry

/-- Bridge from the real-cutoff product to the (10.8) owner at a natural cutoff: for `s : ℕ`,
`primeProduct (s : ℝ)` agrees with `sievePrediction s`, since `⌊(s : ℝ)⌋₊ = s` and the extra
filter `(p : ℝ) ≤ (s : ℝ)` is then automatic for `p ∈ Nat.primesLE s`. (For non-natural `y` the two
products need not agree, because `primeProduct` additionally filters by `(p : ℝ) ≤ y`.) -/
theorem primeProduct_eq_sievePrediction (s : ℕ) :
    primeProduct (s : ℝ) = sievePrediction s :=
  sorry

/-- Bridge used by Proposition 10.3.4 to Mertens' theorem (Theorem 5.3.4): at a natural cutoff
`s`, the real-cutoff product `primeProduct (s : ℝ)` is the canonical Mertens product
`Nat.prodOneSubPrimeReciprocal (s : ℝ)`, since both are products over `Nat.primesLE s` of the
factors `1 - 1/p`. -/
theorem primeProduct_eq_prodOneSubPrimeReciprocal_nat (s : ℕ) :
    primeProduct (s : ℝ) = Nat.prodOneSubPrimeReciprocal (s : ℝ) :=
  sorry

end Ch10

end
