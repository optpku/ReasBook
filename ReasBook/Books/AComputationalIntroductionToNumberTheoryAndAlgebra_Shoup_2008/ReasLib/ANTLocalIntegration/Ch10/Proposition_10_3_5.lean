/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
@[expose] public section
namespace ANT.Ch10
open ANTLocal.RandomPrime Filter
/-- JSON truncation restored from source PDF334/MD19260ff: the final bound is
O(s/log(s)^2), not merely O(pi(s)). q_i uses the previous prime. -/
theorem mean_trial_division_tails (m s : ℕ) (hm : 2 ≤ m) (hs : 2 ≤ s) :
    kappa m s = ∑ i ∈ Finset.Icc 1 (smallPrimes s).length,
      trialTailProbability m s i ∧
    trialTailProbability m s 1 = 1 ∧
    (∀ i : ℕ, 2 ≤ i → i ≤ (smallPrimes s).length →
      trialTailProbability m s i = sigma m ((smallPrimes s).getD (i-2) 0)) ∧
    kappa m s = 1 +
      ∑ i ∈ Finset.Ico 1 (smallPrimes s).length,
        sigma m ((smallPrimes s).getD (i-1) 0) := by sorry

/-- Source regime: s grows at most polynomially in log(m), including fixed cutoffs s≥2. -/
theorem mean_trial_division_asymptotic (s : ℕ → ℕ) (c : ℕ) (hc : 0 < c)
    (hs : ∀ᶠ m : ℕ in atTop, 2 ≤ s m)
    (hsmall : ∀ᶠ m : ℕ in atTop, s m ≤ (ANTLocal.IntRAM.bitLength m)^c) :
    Asymptotics.IsBigO atTop (fun m : ℕ => kappa m (s m))
      (fun m : ℕ => (s m:ℝ) / Real.log (s m)^2) := by sorry
end ANT.Ch10
