/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Primality
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality
/-- Equations (10.3)–(10.4); integer-scaled inequality avoids negative Nat powers. -/
theorem case_three_kernel_growth {n r : ℕ} (F : OddFactorization n r)
    (hn : 1 < n) (hr : 2 ≤ r) :
    2^r * kernelCard n (oddPart n) (minimumH F-1) =
      kernelCard n (oddPart n) (minimumH F) ∧
    kernelCard n (oddPart n) (minimumH F) ≤
      kernelCard n (oddPart n) (twoExponent n) ∧
    2^(r-1) * liarCard n ≤ kernelCard n (oddPart n) (twoExponent n) := by sorry
end ANT.Ch10
