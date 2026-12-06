/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourcePrimalityRuntime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRandomPrime
public import Mathlib.Analysis.Asymptotics.Defs
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- The source loop increments j from2, samples uniformly in0..j-1 and stops on0 or1. -/
theorem incrementing_two_hit_loop_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ANTLocal.RandomIntRAM.ExpectedWithin program []
        (fun out => ∃ j : ℕ, 3 ≤ j ∧ out = [(j : ℤ)]) (K : ℝ≥0∞) C d ∧
      ∀ j : ℕ, 3 ≤ j → ANTLocal.RandomIntRAM.outcomeProbability program
        ANTLocal.RandomIntRAM.noOracles [] (fun out => out = [(j : ℤ)]) =
          4 / ((j : ℝ≥0∞) * ((j-1 : ℕ) : ℝ≥0∞) * ((j-2 : ℕ) : ℝ≥0∞)) := by sorry

end AntStatements.Ch9
