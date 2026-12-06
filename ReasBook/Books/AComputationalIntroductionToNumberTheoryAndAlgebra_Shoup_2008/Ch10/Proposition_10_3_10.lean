/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_9_RunningTime

/-! The first MRS iteration is split into the MR-round and trial-division
work. Each bound weights the actual number of operations performed. -/

#check Ch10.expectedFirstIterationTime_def
#check Ch10.expectedFirstCost_le
#check Ch10.expectedMRTime_isBigO
#check Ch10.expectedTrialDivisionTime_isBigO
