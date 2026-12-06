/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_12
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_3_11_SieveCost

/-! The generation work for small primes is zero when precomputed. The actual sieve work has
order s len(len s), and fits within (10.12) for len(m) ≤ s ≤ len(m)². -/

@[expose] public section

namespace Ch10

open Filter Asymptotics

inductive PrimeSource where
  | precomputed
  | sieveOfEratosthenes
  deriving DecidableEq, Repr

def primeGenerationTime : PrimeSource → ℕ → ℝ
  | .precomputed, _ => 0
  | .sieveOfEratosthenes, s => sievePrimeGenerationCost s

theorem sieveCost_eq_zero_of_precomputed (s : ℕ) : primeGenerationTime .precomputed s = 0 := rfl

theorem sieveCost_onTheFly_eq (s : ℕ) :
    primeGenerationTime .sieveOfEratosthenes s = sievePrimeGenerationCost s := rfl

theorem sieveCost_isBigO_totalTime (k s : ℕ → ℕ)
    (hk : ∀ᶠ m : ℕ in atTop, 1 ≤ k m)
    (hs : ∀ᶠ m : ℕ in atTop, Nat.size m ≤ s m ∧ s m ≤ (Nat.size m)^2) :
    IsBigO atTop (fun m : ℕ ↦ mrsTotalCostEnvelope m (k m) (s m) + sievePrimeGenerationCost (s m))
      (fun m : ℕ ↦ (Nat.size m : ℝ)^4 / (Nat.size (Nat.size m) : ℝ) +
        (k m : ℝ) * (Nat.size m : ℝ)^3) := by
  sorry

end Ch10
