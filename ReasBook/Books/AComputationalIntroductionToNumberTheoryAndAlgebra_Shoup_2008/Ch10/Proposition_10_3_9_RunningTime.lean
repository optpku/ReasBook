/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
public import Mathlib.Analysis.Asymptotics.Defs

/-! Shoup, §10.3.2. The first-candidate expectation weights the executed MR
rounds and the executed trial divisions by their respective bit costs. The
small primes are assumed available, as in the estimate preceding (10.12). -/

@[expose] public section
noncomputable section

namespace Ch10

open ANTLocal.RandomPrime Filter

/-- Cost envelope for MR: the mean number of executed rounds times the
cubic bit-cost budget per round. -/
def expectedMRTime (m k s : ℕ) : ℝ :=
  (Nat.size m : ℝ)^3 * mrsFirstMeanRounds m k s

/-- Cost envelope for trial division: the actual mean division count times
the linear bit-cost budget per division. -/
def expectedTrialDivisionTime (m s : ℕ) : ℝ :=
  (Nat.size m : ℝ) * kappa m s

def expectedFirstIterationTime (m k s : ℕ) : ℝ :=
  expectedMRTime m k s + expectedTrialDivisionTime m s

theorem expectedFirstIterationTime_def (m k s : ℕ) :
    expectedFirstIterationTime m k s =
      expectedMRTime m k s + expectedTrialDivisionTime m s := rfl

/-- Exact first-iteration expectation with arbitrary nonnegative operation
costs. The costs depend on the candidate and the current operation. -/
def expectedFirstCost (m k s : ℕ) (roundCost : ℕ → ℕ → ℝ)
    (divisionCost : ℕ → ℕ → ℝ) : ℝ := by
  classical
  exact (∑ n ∈ Finset.Icc 2 m,
    ((∑ j ∈ Finset.range k,
      (if n ≠ 2 ∧ 1 < n ∧ Odd n ∧ rough n s then
        ANTLocal.Primality.acceptance n j else 0) * roundCost n j) +
     ∑ i ∈ Finset.range (trialCount n s), divisionCost n i)) / ((m - 1 : ℕ) : ℝ)

theorem expectedFirstCost_le (m k s : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k)
    (roundCost divisionCost : ℕ → ℕ → ℝ) (C D : ℝ) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hround : ∀ n ∈ Finset.Icc 2 m, ∀ j < k,
      0 ≤ roundCost n j ∧ roundCost n j ≤ C * (Nat.size m : ℝ)^3)
    (hdivision : ∀ n ∈ Finset.Icc 2 m, ∀ i < trialCount n s,
      0 ≤ divisionCost n i ∧ divisionCost n i ≤ D * (Nat.size m : ℝ)) :
    expectedFirstCost m k s roundCost divisionCost ≤
      C * expectedMRTime m k s + D * expectedTrialDivisionTime m s :=
  sorry

theorem expectedMRTime_isBigO (k s : ℕ → ℕ) (c : ℕ) (hc : 0 < c)
    (hk : ∀ᶠ m : ℕ in atTop, 1 ≤ k m)
    (hs : ∀ᶠ m : ℕ in atTop, 2 ≤ s m ∧ s m ≤ (Nat.size m)^c) :
    Asymptotics.IsBigO atTop (fun m : ℕ ↦ expectedMRTime m (k m) (s m))
      (fun m : ℕ ↦ (Nat.size m : ℝ)^3 / (Nat.size (s m) : ℝ) +
        (k m : ℝ) * (Nat.size m : ℝ)^2) :=
  sorry

theorem expectedTrialDivisionTime_isBigO (s : ℕ → ℕ) (c : ℕ) (hc : 0 < c)
    (hs : ∀ᶠ m : ℕ in atTop, 2 ≤ s m ∧ s m ≤ (Nat.size m)^c) :
    Asymptotics.IsBigO atTop (fun m : ℕ ↦ expectedTrialDivisionTime m (s m))
      (fun m : ℕ ↦ (Nat.size m : ℝ) * (s m : ℝ) / (Nat.size (s m) : ℝ)^2) :=
  sorry

end Ch10
