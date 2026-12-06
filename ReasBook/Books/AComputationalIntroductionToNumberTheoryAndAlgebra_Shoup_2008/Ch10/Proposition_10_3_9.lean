/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Proposition_10_3_9_RunningTime

/-! The OCR opening resumes (10.11). The following decomposition and
component bounds use the actual mean counts of the first MRS iteration. -/

#check ANT.Ch10.first_mrs_round_asymptotic
#check Ch10.expectedFirstIterationTime_def
#check Ch10.expectedFirstCost_le
#check Ch10.expectedMRTime_isBigO
#check Ch10.expectedTrialDivisionTime_isBigO
