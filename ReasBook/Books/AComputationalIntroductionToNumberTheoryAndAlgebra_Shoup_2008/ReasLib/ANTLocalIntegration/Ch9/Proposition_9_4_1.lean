/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceGenerateTest

@[expose] public section
noncomputable section
namespace AntStatements.Ch9.GenerateTest

/-- The actual generate-and-test loop returns its last draw, and its test
accepted that very draw. Every preceding completed round rejected. -/
theorem generate_and_test_output_spec {Ω Y : Type*} (draw : ℕ → Ω → Trial Y)
    (ω : Ω) (h : halts draw ω) :
    ∃ y t, output draw ω = some y ∧
      draw (terminalIndex draw ω) ω = some (y, some (true, t)) ∧
      ∀ i < terminalIndex draw ω, rejected (draw i ω) := by sorry

end AntStatements.Ch9.GenerateTest
