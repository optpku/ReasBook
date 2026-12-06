/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_9_1

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Exercise 4 9 4: source §§4.7–4.8, decimal/continued-fraction conventions explicit. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

def PeriodicFrom {A : Type*} (psi : ℕ → A) (k period : ℕ) : Prop :=
  0 < period ∧ ∀ i : ℕ, k ≤ i → psi (i + period) = psi i

def UltimatelyPeriodic {A : Type*} (psi : ℕ → A) : Prop := ∃ k period : ℕ, PeriodicFrom psi k period

theorem unique_minimal_period_pair {A : Type*} (psi : ℕ → A) (h : UltimatelyPeriodic psi) :
    ∃! pair : ℕ × ℕ, PeriodicFrom psi pair.1 pair.2 ∧
      ∀ k period : ℕ, PeriodicFrom psi k period → pair.1 ≤ k ∧ pair.2 ∣ period := by sorry


/-- Index zero of the Lean stream corresponds to the first printed element. -/
theorem periodicFrom_iff_source_indexing {A : Type*} (psi : ℕ → A) (k period : ℕ) :
    PeriodicFrom (fun i ↦ psi (i + 1)) k period ↔ Definition_4_9_1.isPeriodicAt psi k period := by
  sorry

end ANT.Ch4

end
