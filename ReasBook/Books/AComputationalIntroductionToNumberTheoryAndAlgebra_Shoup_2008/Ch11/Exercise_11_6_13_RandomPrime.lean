/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_13_PrimeDivisorProduct

/-!
# The uniform law on `ℓ`-bit primes and the average of `log Q'_R(y)`

Source (Shoup, Exercise 11.14): let `R` be a random variable uniformly distributed over all
`ℓ`-bit primes. This module owns the explicit finite sample space `Nat.primesInBits ℓ` (primes in
`[2^ℓ, 2^(ℓ+1))`, the standard `ℓ`-bit convention), its membership specification, and the
real-valued average `Nat.logPrimeDivisorAverage ℓ y` of `log Q'_p(y)` over that sample space,
i.e. the source's `E[log Q'_R(y)]` for the uniform law. No generic probability-space bundle is
used: the law is the uniform average over the explicit `Finset`.
Statements only; every theorem-like body is exactly `:= sorry`.
-/

@[expose] public section

namespace Nat

/-- The sample space of `ℓ`-bit primes: the primes `p` with `2 ^ ℓ ≤ p < 2 ^ (ℓ + 1)`, realized as
a filter of `Finset.range (2 ^ (ℓ + 1))`. This is the finite sample space over which the source's
random variable `R` is uniformly distributed. -/
def primesInBits (ℓ : ℕ) : Finset ℕ :=
  (Finset.range (2 ^ (ℓ + 1))).filter (fun p => p.Prime ∧ 2 ^ ℓ ≤ p)

/-- Membership specification for the `ℓ`-bit prime sample space:
`p ∈ primesInBits ℓ ↔ p.Prime ∧ 2 ^ ℓ ≤ p ∧ p < 2 ^ (ℓ + 1)`. -/
theorem mem_primesInBits {ℓ p : ℕ} :
    p ∈ primesInBits ℓ ↔ p.Prime ∧ 2 ^ ℓ ≤ p ∧ p < 2 ^ (ℓ + 1) :=
  sorry

/-- The expected value `E[log Q'_R(y)]` of the source, for `R` uniform over the `ℓ`-bit primes: the
explicit finite average of `Real.log (primeDivisorProductUpTo p y)` over `Nat.primesInBits ℓ`,
divided by the cardinality of that sample space. -/
noncomputable def logPrimeDivisorAverage (ℓ y : ℕ) : ℝ :=
  (∑ p ∈ primesInBits ℓ, Real.log (primeDivisorProductUpTo p y : ℝ)) / (primesInBits ℓ).card

/-- Defining equation of the average `logPrimeDivisorAverage`: it is the `Finset` sum of
`Real.log Q'_p(y)` over the `ℓ`-bit primes divided by their number. -/
theorem logPrimeDivisorAverage_def (ℓ y : ℕ) :
    logPrimeDivisorAverage ℓ y
      = (∑ p ∈ primesInBits ℓ, Real.log (primeDivisorProductUpTo p y : ℝ)) /
          (primesInBits ℓ).card :=
  rfl

end Nat
