/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Assumption_9_10_3

@[expose] public section
namespace AntStatements.Ch9

/-- The terminal 1 is excluded from the tests. Every retained prime keeps its
multiplicity in the trace. -/
theorem rfn_tested_prefix_preserves_primes {m : ℕ} (ns : SourceRSPath m) :
    ns.val.dropLast.filter Nat.Prime = sourceRFNFactors ns := by sorry

alias rfn_testing_retains_prime_multiplicity := rfn_prime_filter_multiplicity
alias rfn_overhead_actual_quadratic := cutoff_product_actual_quadratic_program

end AntStatements.Ch9
