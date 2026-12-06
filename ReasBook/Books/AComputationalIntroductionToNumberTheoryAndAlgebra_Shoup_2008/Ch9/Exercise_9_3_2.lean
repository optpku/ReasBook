/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRejectionModels
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRNSampling
public import Mathlib.Data.Nat.Log
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- B uses one uniform sample r in0..n-1 and returns the indicator r<y. -/
def sourceExpectationToCoin (n : ℕ) [NeZero n] (y : Fin (n + 1)) : PMF Bool :=
  (PMF.uniformOfFintype (Fin n)).map (fun r => decide (r.val < y.val))

/-- The actual composition with arbitrary A output law has success probability E[Y]/n. -/
theorem expectation_to_coin (n : ℕ) [NeZero n] (p : PMF (Fin (n + 1))) :
    ((p.bind (sourceExpectationToCoin n)) true).toReal =
      (∑ y : Fin (n + 1), (y.val : ℝ) * (p y).toReal) / n := by sorry

/-- The threshold coin is produced by a genuine finite random RAM program with the claimed efficient cost. -/
theorem expectation_to_coin_actual_program :
    ∃ program : ANTLocal.RandomIntRAM.Program, ∃ C d K : ℕ, 0 < C ∧ 0 < K ∧
      ∀ n y : ℕ, 0 < n → y ≤ n →
      ANTLocal.RandomIntRAM.ExpectedWithin program [(n : ℤ),(y : ℤ)]
        (fun out => out = [0] ∨ out = [1]) (K * n.size : ℝ≥0∞) C d ∧
      ANTLocal.RandomIntRAM.outcomeProbability program ANTLocal.RandomIntRAM.noOracles
        [(n : ℤ),(y : ℤ)] (fun out => out = [1]) = (y : ℝ≥0∞) / n := by sorry

end AntStatements.Ch9
