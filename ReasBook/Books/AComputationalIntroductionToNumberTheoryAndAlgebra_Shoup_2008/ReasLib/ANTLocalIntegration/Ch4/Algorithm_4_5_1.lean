/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.List.OfFn

/-! # Algorithm 4 5 1: faithful source §§4.3/4.5; actual encoded RAM executions for runtime claims. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

def rootTrial (p : ℕ) (gamma : (ZMod p)ˣ) : (ZMod p)ˣ := gamma ^ ((p - 1) / 4)

noncomputable def firstSuccessfulTrial (p : ℕ) (gamma : ℕ → (ZMod p)ˣ)
    (h : ∃ i, (rootTrial p (gamma i)) ^ 2 = -1) : ℕ := Nat.find h

theorem trial_algorithm_output (p : ℕ) (gamma : ℕ → (ZMod p)ˣ)
    (h : ∃ i, (rootTrial p (gamma i)) ^ 2 = -1) :
    (rootTrial p (gamma (firstSuccessfulTrial p gamma h))) ^ 2 = -1 ∧
      ∀ i, i < firstSuccessfulTrial p gamma h → (rootTrial p (gamma i)) ^ 2 ≠ -1 := by sorry

end ANT.Ch4

end
