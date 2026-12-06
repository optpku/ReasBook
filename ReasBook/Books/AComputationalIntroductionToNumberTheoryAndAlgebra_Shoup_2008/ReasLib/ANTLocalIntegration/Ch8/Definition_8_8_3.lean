/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_8_1_StatisticalDistance
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_7_1_HashFamily
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Combinatorics.HashFamily

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace AntStatements.Ch8


/-- Every Boolean statistical test has advantage at most the statistical distance. -/
theorem statistical_test_advantage {S : Type*} [Fintype S]
    [MeasurableSpace S] [MeasurableSingletonClass S] (p q : PMF S)
    (test : S → Bool) (ε : ℝ) (hε : p.statisticalDistance q ≤ ε) :
    |p.toMeasure.real {s | test s = true} - q.toMeasure.real {s | test s = true}| ≤ ε := by sorry

end AntStatements.Ch8
