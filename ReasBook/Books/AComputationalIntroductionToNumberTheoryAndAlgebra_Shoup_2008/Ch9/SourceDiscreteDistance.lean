/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
@[expose] public section
noncomputable section
namespace AntStatements.Ch9
/-- The usual half-l1 distance on countable PMF laws; agrees with the finite source sum when support is finite. -/
def sourceDiscreteStatisticalDistance {S : Type*} [Countable S]
    (p q : PMF S) : ℝ := (1 / 2) * ∑' s : S, |(p s).toReal - (q s).toReal|
end AntStatements.Ch9
