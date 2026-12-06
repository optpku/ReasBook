/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Primality
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality
/-- Equation (10.2), using the distinct-prime-power factorization of n. -/
theorem power_kernel_card_product {n r : ℕ} (F : OddFactorization n r)
    (hn : 1 < n) (j : ℕ) (hj : j ≤ twoExponent n) :
    kernelCard n (oddPart n) j =
      ∏ i, Nat.gcd (componentT F i * 2 ^ componentH F i) (oddPart n * 2^j) := by sorry
end ANT.Ch10
