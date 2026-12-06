/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_13_PrimeDivisorProduct
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch11.Exercise_11_6_13_RandomPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_2_PrimeCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_6_1_LogarithmicIntegral
public import Mathlib.Data.Nat.Totient
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Exercise 11.6.13 (source Exercise 11.14, §11.3)

Expected `log Q'_R(y)` for a random `ℓ`-bit prime

Source (Shoup, Exercise 11.14, continuing Exercise 11.13): let `Q'_p(y)` denote the product of all
the primes `qᵢ` dividing `p - 1` with `qᵢ ≤ y`, so that `Q'_p(y) ∣ Q_p(y)`. Let `R` be uniformly
distributed over all `ℓ`-bit primes and assume `y ≤ 2 ^ (ℓ / 3)`. Then, assuming Conjecture 5.22
(GRH for primes in arithmetic progressions), asymptotically as `ℓ → ∞`,
`E[log Q'_R(y)] = log y + O(1)`.

Formalization map: `Q'_p(y)` is the concrete `ℕ`-valued `Nat.primeDivisorProductUpTo p y`
(`Ch11.Exercise_11_6_13_PrimeDivisorProduct`), `Q_p(y)` is `DiscreteLog.Qp`, the uniform law on
`ℓ`-bit primes is the explicit finite sample space `Nat.primesInBits ℓ`, and the expected value is
the finite average `Nat.logPrimeDivisorAverage ℓ y` (`Ch11.Exercise_11_6_13_RandomPrime`). The
bound `y` may depend on `ℓ`, so it is a sequence `y : ℕ → ℕ`; the source condition
`y ≤ 2 ^ (ℓ / 3)` is the eventual hypothesis `h_y_bound`, and `O(1)` is
`Asymptotics.IsBigO atTop _ (fun _ ↦ (1 : ℝ))`.

The estimate does not need Conjecture 5.22: it follows from the per-prime elementary bounds
`0 ≤ log Q'_p(y) ≤ log y` over the sample space, together with `log (y ℓ) ≤ ℓ / 3` eventually,
which follows from the growth hypothesis `y ℓ ≤ 2 ^ (ℓ / 3)` and `Real.log_le_iff_le_exp`.
A separate positivity hypothesis `1 ≤ y ℓ` is not added: the per-prime bounds are recorded by the
foundation module under its own explicit `2 ≤ y` side condition, and the main statement carries
only the source's growth condition on `y`.

Statements only; the theorem body is exactly `:= sorry`.
-/

@[expose] public section

open Filter Asymptotics

/-- **Exercise 11.6.13 (source Exercise 11.14, §11.3): the expected value of `log Q'_R(y)` is
`log y + O(1)`.** Let `y : ℕ → ℕ` be the source's bound, eventually satisfying
`y ℓ ≤ 2 ^ (ℓ / 3)`, and let `R` be uniform over the `ℓ`-bit primes, explicitly the average
`Nat.logPrimeDivisorAverage ℓ (y ℓ)` over `Nat.primesInBits ℓ`.
Then, as `ℓ → ∞`, `logPrimeDivisorAverage ℓ (y ℓ) - log (y ℓ) = O(1)`, i.e.
`E[log Q'_R(y)] = log y + O(1)` in the source's notation. The estimate follows from the elementary
bounds `0 ≤ log Q'_R(y) ≤ log y`, so no arithmetic-progressions input (Conjecture 5.22) is
required. -/
theorem exercise_11_6_13_expected_log_primeDivisorProduct
    (y : ℕ → ℕ)
    (hPrimeCounting : ∀ x : ℝ, 2 ≤ x → ∀ d a : ℕ, 2 ≤ d → a.Coprime d →
      |(Nat.primesInAP x d a : ℝ) - Nat.logarithmicIntegral x / (d.totient : ℝ)| ≤
        Real.sqrt x * (Real.log x + 2 * Real.log (d : ℝ)))
    (h_y_pos : ∀ᶠ ℓ in atTop, 0 < y ℓ)
    (h_y_bound : ∀ᶠ ℓ in atTop, (y ℓ : ℝ) ≤ (2 : ℝ) ^ ((ℓ : ℝ) / 3)) :
    IsBigO atTop
      (fun ℓ ↦ Nat.logPrimeDivisorAverage ℓ (y ℓ) - Real.log (y ℓ : ℝ))
      (fun _ ↦ (1 : ℝ)) :=
  sorry

-- Canonical anchors for Exercise 11.6.13: the source quantity `Q'_p(y)`, the prime-power product
-- `Q_p(y)` with its divisibility owner, the `ℓ`-bit prime sample space and average, and the `O(1)`
-- notation. Conjecture 5.22 is not needed for this elementary estimate and is not imported.
#check Nat.primeDivisorProductUpTo
#check Nat.primeDivisorProductUpTo_dvd_Qp
#check Nat.primeDivisorProductUpTo_ne_zero
#check DiscreteLog.Qp
#check DiscreteLog.Qp_dvd
#check Nat.primesInBits
#check Nat.mem_primesInBits
#check Nat.logPrimeDivisorAverage
#check Asymptotics.IsBigO
