/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_3_9_Asymptotics

/-!
# Exercise 5.3.9: the strengthened form of Mertens' theorem

Shoup, Exercise 5.12: for some constant `B₁` one has `∏_{p ≤ x} (1 - 1/p) ∼ B₁ / log x`. The
constant is the concrete owner `Nat.mertensConstantB₁`, the limit of
`log x · ∏_{p ≤ x} (1 - 1/p)` (`Nat.mertensConstantB₁_spec`); the printed value
`B₁ ≈ 0.561459483566885` is contextual and is not estimated here. The cut `p ≤ x` is the
canonical real-indexed cut `p ≤ ⌊x⌋₊`, matching `Nat.prodOneSubPrimeReciprocal`. The strengthening
input is Exercise 5.3.8 (`∑_{p ≤ x} 1/p = log log x + A + o(1)`); it is not a hypothesis.
-/

@[expose] public section

open Filter Asymptotics

namespace Nat

/-- Exercise 5.3.9 (source: Exercise 5.12): the Euler product over the primes up to `x`,
`∏_{p ≤ x} (1 - 1/p)`, is asymptotically equivalent to `B₁ / log x`, where `B₁` is the Mertens
constant `Nat.mertensConstantB₁ ≈ 0.561459483566885`. -/
theorem prodOneSubPrimeReciprocal_mertensConstantB₁_div_log_asymptotic :
    (fun x : ℝ ↦ prodOneSubPrimeReciprocal x) ~[atTop]
      (fun x : ℝ ↦ mertensConstantB₁ / Real.log x) :=
  sorry

end Nat
