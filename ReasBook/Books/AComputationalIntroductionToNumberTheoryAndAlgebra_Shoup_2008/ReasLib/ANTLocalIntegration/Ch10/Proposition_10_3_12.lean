/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_11

/-! Equation (10.12). Each independent MRS trial samples uniformly from 2
through m. Total expected work is the first-trial mean divided by the
acceptance probability. This estimate assumes that the small primes are available. -/

@[expose] public section
noncomputable section

namespace Ch10

open ANTLocal.RandomPrime Filter

def mrsTrialAcceptanceProbability (m k s : ℕ) : ℝ :=
  (∑ n ∈ Finset.Icc 2 m, mrsAcceptance n k s) / ((m - 1 : ℕ) : ℝ)

def mrsTotalCostEnvelope (m k s : ℕ) : ℝ :=
  expectedFirstIterationTime m k s / mrsTrialAcceptanceProbability m k s

/-- The original total-time estimate for a cutoff between ℓ and ℓ². -/
theorem expectedTotalTime_isBigO_lenEqBound (k s : ℕ → ℕ)
    (hk : ∀ᶠ m : ℕ in atTop, 1 ≤ k m)
    (hs : ∀ᶠ m : ℕ in atTop, Nat.size m ≤ s m ∧ s m ≤ (Nat.size m)^2) :
    Asymptotics.IsBigO atTop (fun m : ℕ ↦ mrsTotalCostEnvelope m (k m) (s m))
      (fun m : ℕ ↦ (Nat.size m : ℝ)^4 / (Nat.size (Nat.size m) : ℝ) +
        (k m : ℝ) * (Nat.size m : ℝ)^3) :=
  sorry

/-- Equation (10.12) also applies to an actual fair-bit RAM implementation
with the uniform candidate draw and the MRS rejection-sampling output law.
The sieve cost is covered separately in the following remark. -/
theorem mrs_randomPrime_expectedTime :
    ∃ P : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ m k s : ℕ, 2 ≤ m → 1 ≤ k → 2 ≤ s →
      Nat.size m ≤ s → s ≤ (Nat.size m)^2 →
      let ell : ℝ := Nat.size m
      ANTLocal.RandomIntRAM.ExpectedWithin P [(m : ℤ), (k : ℤ), (s : ℤ)]
        (rangeOutput m)
        (ENNReal.ofReal (A * (ell^4 / (Nat.size (Nat.size m) : ℝ) + k * ell^3)))
        C d ∧
      HasOutputLaw P [(m : ℤ), (k : ℤ), (s : ℤ)] (mrsMass m k s) :=
  sorry

end Ch10
