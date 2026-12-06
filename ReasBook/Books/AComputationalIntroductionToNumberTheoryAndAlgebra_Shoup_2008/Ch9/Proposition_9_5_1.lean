/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceRPTrialRuntime

/-! First RP iteration with the actual uniform candidate and one-sided test.
The JSON stops mid-condition; the complete source gives the composite and prime
conditional acceptance clauses. -/

@[expose] public section
namespace AntStatements.Ch9
alias N₁_isUniform_P95_1 := rp_first_iteration_law
alias expectedFirstIterationTime_bound_P95_1 := rp_actual_first_iteration
end AntStatements.Ch9
