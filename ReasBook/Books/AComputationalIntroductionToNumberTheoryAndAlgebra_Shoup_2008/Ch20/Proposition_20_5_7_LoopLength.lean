/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.Defs
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_2

/-! The actual mean number of EDF rounds is the tail-sum expectation
of the independent binary splitting law, PDF pp. 550–551. -/

open Filter Asymptotics

public section

namespace EdFComplexity

noncomputable def expectedLoopIters (r : ℕ) : ℝ :=
  (ANTLocal.Ch20.EDFPartitions.expectedLoops r).toReal

def loopLengthOfRep (r : ℕ) (rep : ℕ → ℕ) : ℕ :=
  (Finset.range r).sup fun i ↦ (Finset.range r).sup fun j ↦ if i < j then rep (i * r + j) else 0

theorem loopLengthOfRep_ge_iff (r n : ℕ) (rep : ℕ → ℕ) (hn : 0 < n) :
    n ≤ loopLengthOfRep r rep ↔
      ∃ i ∈ Finset.range r, ∃ j ∈ Finset.range r, i < j ∧ n ≤ rep (i * r + j) :=
  sorry

theorem loopLength_isBigO :
    (fun r : ℕ ↦ expectedLoopIters r) =O[Filter.atTop] fun r : ℕ ↦ (Nat.size r : ℝ) :=
  sorry

theorem not_expectedLoopIters_isLittleO :
    ¬ (fun r : ℕ ↦ expectedLoopIters r) =o[Filter.atTop] fun r : ℕ ↦ (Nat.size r : ℝ) :=
  sorry

end EdFComplexity
