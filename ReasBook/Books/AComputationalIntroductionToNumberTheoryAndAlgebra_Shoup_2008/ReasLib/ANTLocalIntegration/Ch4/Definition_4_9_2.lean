/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_9_4

/-! # Definition 4 9 2: source §§4.7–4.8, decimal/continued-fraction conventions explicit. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

noncomputable def minimalPeriodPair {A : Type*} (psi : ℕ → A) : ℕ × ℕ := by
  classical
  exact if h : UltimatelyPeriodic psi then (unique_minimal_period_pair psi h).choose else (0, 0)

noncomputable def sequencePreperiod {A : Type*} (psi : ℕ → A) : ℕ := (minimalPeriodPair psi).1
noncomputable def sequencePeriod {A : Type*} (psi : ℕ → A) : ℕ := (minimalPeriodPair psi).2

def PurelyPeriodic {A : Type*} (psi : ℕ → A) : Prop :=
  UltimatelyPeriodic psi ∧ sequencePreperiod psi = 0

theorem purelyPeriodic_iff {A : Type*} (psi : ℕ → A) :
    PurelyPeriodic psi ↔ ∃ period : ℕ, PeriodicFrom psi 0 period := by sorry

end ANT.Ch4

end
