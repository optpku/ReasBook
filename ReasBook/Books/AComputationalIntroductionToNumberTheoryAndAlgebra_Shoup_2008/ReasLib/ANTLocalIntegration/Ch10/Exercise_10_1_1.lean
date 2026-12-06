/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Primality
@[expose] public section
namespace ANT.Ch10
/-- Source Exercise 10.1, also valid at the even prime 2. -/
theorem prime_iff_unit_full_order (n : ℕ) (hn : 1 < n) :
    n.Prime ↔ ∃ a : (ZMod n)ˣ, orderOf a = n-1 := by sorry
end ANT.Ch10
