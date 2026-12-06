/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Primality

/-! Composite-output probability for the actual repeated Miller–Rabin sampling law. -/

@[expose] public section

namespace Ch10

open ANTLocal.Primality

noncomputable abbrev gammaMR := ANTLocal.Primality.gamma

theorem gammaMR_def (m k : ℕ) :
    gammaMR m k = ∑ n ∈ (Finset.Icc 2 m).filter (fun n ↦ ¬ n.Prime), rpMass m k n := rfl

theorem gammaMR_nonneg (m k : ℕ) : 0 ≤ gammaMR m k := by sorry

theorem gammaMR_le_one (m k : ℕ) : gammaMR m k ≤ 1 := by sorry

end Ch10
