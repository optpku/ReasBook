/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Algorithm_9_10_1

/-! RFN generates the actual prime subsequence of the RS trace, then tests
the cutoff product against m and the independently drawn threshold. -/

@[expose] public section
namespace AntStatements.Ch9
alias rfn_generate_and_test_phases := sourceRFNTrialAlgorithm
end AntStatements.Ch9
