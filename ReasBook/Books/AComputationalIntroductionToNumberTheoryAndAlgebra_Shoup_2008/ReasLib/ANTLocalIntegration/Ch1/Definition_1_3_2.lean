/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_3_2

/-! Library interface for the unchanged chapter module `Ch1.Definition_1_3_2`. -/

#check @Int.IsCommonMultiple
#check @Int.IsLeastCommonMultiple
#check @Int.isLeastCommonMultiple_iff
#check @Int.isCommonMultiple_iff
#check @Int.IsLeastCommonMultiple.nonneg
#check @Int.IsLeastCommonMultiple.isCommonMultiple
#check @Int.IsLeastCommonMultiple.left_dvd
#check @Int.IsLeastCommonMultiple.right_dvd
#check @Int.IsLeastCommonMultiple.dvd_of_isCommonMultiple
#check @Int.isLeastCommonMultiple_lcm
#check @Int.exists_isLeastCommonMultiple
#check @Int.isLeastCommonMultiple_iff_eq_lcm
#check @Int.lcm_eq_iff_isLeastCommonMultiple
#check @Int.isLeastCommonMultiple_eq_zero_of_eq_zero_left
#check @Int.isLeastCommonMultiple_eq_zero_of_eq_zero_right
#check @Int.lcm_eq_zero_iff_lcm
#check @Int.padicValInt_lcm
#check @Int.padicValInt_eq_max_of_eq_lcm
#check @Int.eq_lcm_of_forall_padicValInt_eq_max
#check @Int.lcm_le_of_pos_of_isCommonMultiple
#check @Int.lcm_isLeast_of_pos_of_isCommonMultiple
#check @Int.lcm_eq_prod_padicValInt_max
