/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Notation_9_10_1_GFactor

/-!
# Notation 9.10.1: the factor `g(m) = ∏_{p ≤ m} (1 - 1/p)`

In §9.6, for the input `m` of Algorithm RFN, the source denotes by `g(m)` the product
`∏_{p ≤ m} (1 - 1/p)` over the primes `p ≤ m`. The owner `RFNSetup.gFactor` (whose
declaration carries the label) and its companion API live in the sibling module
`Ch9/Notation_9_10_1_GFactor.lean`.
-/

public section

open scoped BigOperators

namespace RFNSetup

/- Notation 9.10.1: canonical representation check of the RFN factor `g(m)`, the concrete real
product `gFactor m = ∏ p ∈ Nat.primesLE m, ((1 : ℝ) - 1 / (p : ℝ))` over the primes `p ≤ m`. -/
#check @gFactor

#check @gFactor_def
#check @gFactor_eq_prod_range
#check @gFactor_eq_ite_prime
#check @gFactor_pos
#check @gFactor_antitone
#check @gFactor_zero
#check @gFactor_one
#check @gFactor_eq_sum_testMass

end RFNSetup

end
