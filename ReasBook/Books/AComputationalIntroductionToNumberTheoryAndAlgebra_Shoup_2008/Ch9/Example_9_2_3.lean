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

/-- Concatenated execution words account for the actual random output of A, rather than fixing it in advance. -/
theorem serial_composition_halting {X Y Z : Type*} (A : SourceWordProgram X Y)
    (B : SourceWordProgram Y Z)
    (hA : ∀ x, sourceHaltingMass (A.paths x) = 1)
    (hB : ∀ y, sourceHaltingMass (B.paths y) = 1) :
    ∀ x, sourceHaltingMass (sourceSerialPaths A B x) =
      ∑' u : A.paths x, sourceWordWeight u.val *
        ∑' v : B.paths (A.output x u.val), sourceWordWeight v.val ∧
      sourceHaltingMass (sourceSerialPaths A B x) = 1 := by sorry

end AntStatements.Ch9
