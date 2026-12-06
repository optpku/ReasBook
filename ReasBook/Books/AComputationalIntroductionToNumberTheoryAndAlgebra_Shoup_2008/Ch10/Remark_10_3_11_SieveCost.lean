/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Remark_5_4_2_SieveCost
public import Mathlib.Data.Nat.Size

/-! The actual sieve array count, including initialization, outer flag tests and clearing. -/

@[expose] public section

namespace Ch10

open Filter Asymptotics

def sievePrimeGenerationCost (s : ℕ) : ℝ := (PrimeSieveTime.sieveWork s : ℝ)

theorem sievePrimeGenerationCost_def (s : ℕ) :
    sievePrimeGenerationCost s = ((Nat.sieveArrayRun s).2 : ℝ) := by sorry

theorem sievePrimeGenerationCost_nonneg (s : ℕ) : 0 ≤ sievePrimeGenerationCost s := by sorry

theorem sievePrimeGenerationCost_isBigO :
    IsBigO atTop sievePrimeGenerationCost
      (fun s : ℕ ↦ (s : ℝ) * Nat.size (Nat.size s)) := by
  sorry

end Ch10
