/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceExecutionModels
public import Mathlib.Probability.Distributions.Geometric
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal Topology
namespace AntStatements.Ch9
attribute [local instance] Classical.propDecidable

/-- Branching after the Boolean test preserves almost-sure halting; the branch is chosen by the actual test output. -/
theorem conditional_composition_halting {X Y : Type*} (A : SourceWordProgram X Bool)
    (B C : SourceWordProgram X Y)
    (hA : ∀ x, sourceHaltingMass (A.paths x) = 1)
    (hB : ∀ x, sourceHaltingMass (B.paths x) = 1)
    (hC : ∀ x, sourceHaltingMass (C.paths x) = 1) :
    ∀ x, sourceHaltingMass (sourceConditionalPaths A B C x) = 1 := by sorry

end AntStatements.Ch9
