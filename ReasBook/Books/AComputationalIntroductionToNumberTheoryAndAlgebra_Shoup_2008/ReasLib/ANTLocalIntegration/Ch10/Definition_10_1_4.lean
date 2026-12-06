/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Primality
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality
abbrev rho (n t j : ℕ) := powerMap n t j
/-- The preimage of {±1} has at most twice the kernel cardinality. -/
theorem case_three_liar_preimage {n r : ℕ} (F : OddFactorization n r)
    (hn : 1 < n) (hr : 2 ≤ r) :
    sourceLiars n ⊆ {a | rho n (oddPart n) (minimumH F-1) a = 1 ∨
      rho n (oddPart n) (minimumH F-1) a = -1} ∧
    liarCard n ≤ 2 * kernelCard n (oddPart n) (minimumH F-1) := by sorry
end ANT.Ch10
