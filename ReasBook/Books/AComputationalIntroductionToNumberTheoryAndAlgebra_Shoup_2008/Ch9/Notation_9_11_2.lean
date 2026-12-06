/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceNoisyFactored
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Remark_9_10_3

@[expose] public section
noncomputable section
namespace AntStatements.Ch9

alias rfnFirstTestError := sourceNoisyRFNError
alias rfnFirstErrorProbability := sourceRFNDelta

def rfnFinalOutputError (out : List ℕ × Bool) : Prop := ∃ p ∈ out.1, ¬ p.Prime

theorem rfn_noisy_final_error_flag (m : ℕ) [NeZero m] (test : SourcePrimalityTest)
    (out : List ℕ × Bool) (hout : out ∈ (sourceNoisyRFNFinal m test).support) :
    out.2 = true ↔ rfnFinalOutputError out := by sorry

end AntStatements.Ch9
