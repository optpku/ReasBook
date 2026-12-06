/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceGenerateTest
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRPTrialRuntime

@[expose] public section
namespace AntStatements.Ch9
open GenerateTest

/-- For a fresh RP trial trace, L, Z, N, Z₁ and N₁ are its actual stopping
count, total time, output, first-trial time and first candidate. -/
alias rpRunIterationCount := GenerateTest.iterationCount
alias rpRunTotalTime := GenerateTest.totalTime
alias rpRunOutput := GenerateTest.output
alias rpRunFirstTime := GenerateTest.firstTime
alias rpRunFirstCandidate := GenerateTest.firstDraw
alias rpRunFirstHaltingEvent := GenerateTest.firstHaltingEvent

def rpRunFirstCompositeEvent {Ω : Type*} (draw : ℕ → Ω → Trial ℕ) : Set Ω :=
  {ω | ∃ n, firstDraw draw ω = some n ∧ 2 ≤ n ∧ ¬ n.Prime}

def rpRunBitLength (m : ℕ) : ℕ := m.size

end AntStatements.Ch9
