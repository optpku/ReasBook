/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Remark_15_5_6
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch15.Remark_15_5_5

public section

namespace Ch15

/-! The quadratic sieve is a practical improvement to Algorithm SEF.
The source describes its running-time analysis as heuristic. -/
alias quadratic_sieve_conditional_comparison := ANTLocal.Ch15.QSOptimization.conditional_dense_qs
alias quadratic_sieve_smaller_exponent_constant := quadraticSieve_constant_lt_two

end Ch15
