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
local instance : MeasurableSpace (List Bool) := ⊤
local instance : MeasurableSingletonClass (List Bool) := ⟨by intro; trivial⟩
attribute [local instance] Classical.propDecidable

/-- Running time and output are functions on the actual prefix-free exact paths for the fixed input. -/
def sourceRunningTime {X Y : Type*} (A : SourceWordProgram X Y) (x : X) : A.paths x → ℕ :=
  fun w => w.val.length

def sourceOutputLaw {X Y : Type*} (A : SourceWordProgram X Y) (x : X)
    (h : sourceHaltingMass (A.paths x) = 1) : PMF Y :=
  (sourceExecLaw A x h).map (fun w => A.output x w.val)

/-- The possibly infinite expectation is the nonnegative integral of actual path length. -/
theorem source_expected_runtime_definition {X Y : Type*} (A : SourceWordProgram X Y) (x : X)
    (h : sourceHaltingMass (A.paths x) = 1) :
    (∀ w : A.paths x, sourceRunningTime A x w = w.val.length) ∧
    sourceExpectedRuntime A x =
      ∫⁻ w, (sourceRunningTime A x w : ℝ≥0∞) ∂(sourceExecLaw A x h).toMeasure := by sorry

end AntStatements.Ch9
