/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch17.Exercise_17_9_1

@[expose] public section

namespace Ch17.Assumption_17_9_1

/-- Standing assumption for the fast-arithmetic exercises: M is
well-behaved and bounds actual executions of a polynomial multiplier. -/
def MultiplicationAssumption (R : Type*) [CommRing R] (M : ℕ → ℝ) : Prop :=
  ANTLocal.IntRAM.WellBehaved M ∧ ANTLocal.Ch17.Fast.MultiplicationBound R M

theorem assumption_17_9_1 (R : Type*) [CommRing R] (M : ℕ → ℝ) :
    MultiplicationAssumption R M ↔
      ANTLocal.IntRAM.WellBehaved M ∧ ANTLocal.Ch17.Fast.MultiplicationBound R M := Iff.rfl

end Ch17.Assumption_17_9_1
