/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Algorithm_9_10_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Proposition_9_10_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Proposition_9_10_6

@[expose] public section
namespace AntStatements.Ch9

/-- K₁ is the number of values produced by the first RS trace, including
its terminal 1. Y₁ is its cutoff product. -/
def rfnFirstK {m : ℕ} (o : SourceRSPath m × Fin m) : ℕ := o.1.val.length

def rfnFirstY {m : ℕ} (o : SourceRSPath m × Fin m) : ℕ :=
  sourceCutoffProduct m (sourceRFNFactors o.1)

alias rfnFirstHalts := sourceRFNAccept

/-- Y is the integer represented by the accepted list of factors. -/
def rfnRunY (fs : List ℕ) : ℕ := fs.prod

/-- Z₁ and Z are accumulated instruction counts of their actual machine
states, using the first-iteration program and the full rejection program. -/
alias rfnRunTime := ANTLocal.RandomIntRAM.State.time
alias rfnFirstRunTimeProgram := rfn_first_iteration_actual_time
alias rfnTotalRunTimeProgram := rfn_actual_expected_runtime

end AntStatements.Ch9
