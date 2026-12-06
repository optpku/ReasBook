/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_6_1_FactorialThreshold
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Asymptotics of the factorial threshold `F(n)` (Remark 8.6.2)

In the proof of Theorem 8.29 (§8.6, balls and bins) one puts `k := F(n)`, where
`Nat.factorialThreshold` is the smallest positive integer `k` with `k! ≥ n`. Taking logarithms of
`n ≤ k! ≤ n * k` and
estimating `log k!` by an integral gives `log n ∼ k log k`, and taking logarithms again gives
`log log n ∼ log k`. Hence `log n ∼ k log log n`, which yields Claim 2,
`F(n) ∼ log n / log log n`. This module records that final asymptotic fact.
-/

open Filter Asymptotics Nat

public section

namespace BallsAndBins

/-- Remark 8.6.2: with `k := F(n)` the smallest positive integer with `k! ≥ n`, the source
derives `log n ∼ k log k ∼ k log log n`, whence `F(n) ∼ log n / log log n` as `n → ∞`. -/
theorem factorialThreshold_isEquivalent :
    IsEquivalent atTop (fun n : ℕ ↦ (Nat.factorialThreshold n : ℝ))
      (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))) := sorry

end BallsAndBins

end
