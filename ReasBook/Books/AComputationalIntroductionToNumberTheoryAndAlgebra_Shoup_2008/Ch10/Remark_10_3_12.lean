/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_12

/-! The sieve improves the dominant fourth-power bound by a factor of order len(ℓ)
for fixed round count, or more generally when k*len(ℓ) ≤ ℓ eventually.
The k*ℓ³ term in (10.12) remains. -/

@[expose] public section

namespace Ch10

open Filter Asymptotics

theorem sievedExpectedTime_lenImprovement (k s : ℕ → ℕ)
    (hk : ∀ᶠ m : ℕ in atTop, 1 ≤ k m)
    (hs : ∀ᶠ m : ℕ in atTop, Nat.size m ≤ s m ∧ s m ≤ (Nat.size m)^2)
    (hrounds : ∀ᶠ m : ℕ in atTop, k m * Nat.size (Nat.size m) ≤ Nat.size m) :
    IsBigO atTop (fun m : ℕ ↦ mrsTotalCostEnvelope m (k m) (s m))
      (fun m : ℕ ↦ (Nat.size m : ℝ)^4 / (Nat.size (Nat.size m) : ℝ)) := by
  sorry

end Ch10
