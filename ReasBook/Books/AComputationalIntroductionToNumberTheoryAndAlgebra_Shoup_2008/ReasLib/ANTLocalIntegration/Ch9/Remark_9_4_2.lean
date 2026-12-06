/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceGenerateTest

@[expose] public section
noncomputable section
open MeasureTheory
open scoped ENNReal

namespace AntStatements.Ch9.GenerateTest

/-- The three analysis questions concern the actual stopping rule and execution
trace. Divergence has no output and infinite elapsed time. -/
def haltsWithProbabilityOne {Ω Y : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (draw : ℕ → Ω → Trial Y) : Prop :=
  μ {ω | halts draw ω} = 1

def expectedRuntime {Ω Y : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (draw : ℕ → Ω → Trial Y) : ℝ≥0∞ :=
  ∫⁻ ω, totalTime draw ω ∂μ

def outputLaw {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace (Option Y)]
    (μ : Measure Ω) (draw : ℕ → Ω → Trial Y) : Measure (Option Y) :=
  μ.map (output draw)

end AntStatements.Ch9.GenerateTest
