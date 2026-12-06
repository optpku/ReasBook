/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.EqualDegree.TraceAdd
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.ANTLocalIntegration.Ch20.Theorem_20_5_1

@[expose] public section
namespace ANTLocal.Ch20.EDFMachine
open ANTLocal.Computation.FieldRAM ANTLocal.Ch20.FrobeniusMachine
open ANTLocal.Ch20.FrobeniusTestMachine ANTLocal.Ch20.FrobeniusMachine.IPTInput
open ANTLocal.Ch20.DdfMachine ANTLocal.Ch20.Proposal.RIP ANTLocal.Ch20.DistinctDegree
open ANTLocal.Ch17.DenseBezout ANTLocal.Ch17.LongRemainder

def tracePassSetup : List Assignment :=
  [.add 0 120 130,.const 4 0,.add 5 129 130,.add 8 120 130,.add 9 123 130,
   .add 10 123 130,.add 11 122 130]

/-- One cycle sets the product registers, computes a modular square, resets
the coefficient cursor, and adds the sample while recycling the scratch. -/
def tracePassCode (entry : ℕ) : Program :=
  controlTape tracePassSetup ++ modularProductCode (entry+7) ++
    [.natConst 125 0] ++ traceAddCode (entry+51)

def traceLoopCode (entry : ℕ) : Program :=
  [.branchNatEq 131 130 (entry+62) (entry+1)] ++ tracePassCode (entry+1) ++
    [.natSub 131 131 124,.jump entry]

theorem traceLoopCode_length (entry : ℕ) : (traceLoopCode entry).length=62 := rfl

def traceCompareSetup : List Assignment :=
  [.add 17 120 130,.add 18 123 130,.const 20 9,.mul 20 20 120,.add 20 20 124]

def traceGcdCode (entry : ℕ) : Program :=
  controlTape traceCompareSetup ++ comparePackingCode (entry+5) ++
    (denseGcdUnitProgram.take 48).map (comparisonRelocate (entry+45) (entry+45+48))

theorem traceGcdCode_length (entry : ℕ) : (traceGcdCode entry).length=93 := rfl

def traceDivideSetup : List Assignment :=
  .add 61 120 130 :: exactQuotientSetup

/-- Normalize the first child and divide the preserved input by it. Degree
zero and full degree are valid outputs and mark unsuccessful split attempts. -/
def traceDivideCode (entry ret : ℕ) : Program :=
  normalizePackedCode entry ++ controlTape traceDivideSetup ++
    Quotient.quotientCode (entry+22) ret

theorem traceDivideCode_length (entry ret : ℕ) : (traceDivideCode entry ret).length=40 := rfl

def traceTrialCode (entry ret : ℕ) : Program :=
  traceLoopCode entry ++ traceGcdCode (entry+62) ++ traceDivideCode (entry+155) ret

theorem traceTrialCode_length (entry ret : ℕ) : (traceTrialCode entry ret).length=195 := by
  simp [traceTrialCode,traceLoopCode_length,traceGcdCode_length,traceDivideCode_length]

theorem tracePassCode_length (entry : ℕ) : (tracePassCode entry).length=59 := rfl

end ANTLocal.Ch20.EDFMachine
end
