/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Assumption_9_4_2

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AntStatements.Ch9.GenerateTest

/-- Here `iterationCount`, `totalTime` and `output` are the source's `L,Z,Y`.
The first iteration gives `firstTime` and `firstDraw` (`Z₁,Y₁`).
The event `firstHaltingEvent` is `H₁` and `possibleOutputs generator` is `T`.
A possible generator value and an accepting test run with positive mass give
strictly positive probability of stopping in the first iteration. -/
theorem haltsFirstIteration_probability_pos {Ω Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace (Trial Y)] [MeasurableSingletonClass (Trial Y)] [Countable Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (generator : PMF (Option (Y × ℕ)))
    (test : Y → PMF (Option (Bool × ℕ))) (overhead : ℕ)
    (draw : ℕ → Ω → Trial Y)
    (hlaw : HasLaw (draw 0) (trialLaw generator test overhead).toMeasure μ)
    (h : StandingAssumptions generator test) :
    0 < μ (firstHaltingEvent draw) := by sorry

end AntStatements.Ch9.GenerateTest
