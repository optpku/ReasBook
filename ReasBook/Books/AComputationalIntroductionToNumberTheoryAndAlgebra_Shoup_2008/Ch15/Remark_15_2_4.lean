/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_2_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Proposition_15_2_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Exercise_15_2_6
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Lemma_15_2_1

/-! A non-failure SEDL output is the requested discrete logarithm. The following
results specify its expected time, choice of smoothness parameter, and exact
failure probability. -/

#check @Ch15.sedlStageTwo_success_modEq
#check @ANTLocal.Ch15.SEDLAnalysis.sedl_expectedRunTime_le
#check @Ch15.smoothnessCost_isMinOn
#check @Ch15.sedlFailureProbability_eq_one_div
