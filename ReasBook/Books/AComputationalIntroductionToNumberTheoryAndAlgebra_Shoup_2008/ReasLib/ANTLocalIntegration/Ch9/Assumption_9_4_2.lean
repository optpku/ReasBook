/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceGenerateTest

@[expose] public section
open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace AntStatements.Ch9.GenerateTest

/-- The generator halts almost surely. Each test at a possible generator output
halts almost surely. At least one possible output has a positive acceptance mass. -/
def StandingAssumptions {Y : Type*} (generator : PMF (Option (Y × ℕ)))
    (test : Y → PMF (Option (Bool × ℕ))) : Prop :=
  generator none = 0 ∧
    (∀ y ∈ possibleOutputs generator, test y none = 0) ∧
    ∃ y ∈ possibleOutputs generator, ∃ t : ℕ, 0 < test y (some (true, t))

/-- With fresh independent iterations, the standing assumptions imply almost-sure
termination of the actual generate-and-test loop. -/
theorem haltsAlmostSurely {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace (Trial Y)]
    [MeasurableSingletonClass (Trial Y)] [Countable Y]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (generator : PMF (Option (Y × ℕ)))
    (test : Y → PMF (Option (Bool × ℕ))) (overhead : ℕ)
    (draw : ℕ → Ω → Trial Y) (hlaw : ∀ i, HasLaw (draw i)
      (trialLaw generator test overhead).toMeasure μ)
    (hind : iIndepFun draw μ) (h : StandingAssumptions generator test) :
    μ {ω | halts draw ω} = 1 := by sorry

end AntStatements.Ch9.GenerateTest
