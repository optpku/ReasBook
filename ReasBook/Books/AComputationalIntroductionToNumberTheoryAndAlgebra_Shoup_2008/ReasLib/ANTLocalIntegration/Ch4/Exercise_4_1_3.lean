/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid

/-! # Exercise 4 1 3: faithful source Euclid trace and bit-RAM contract. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch4

theorem euclid_two_step_halving (a b i : ℕ) (hab : b ≤ a)
    (hi : 1 ≤ i) (hi' : i ≤ Euclid.divisions a b) :
    2 * Euclid.r a b (i + 1) ≤ Euclid.r a b (i - 1) := by sorry

/-- A quantitative form of O(len b) divisions, including the b=0 convention. -/
theorem euclid_divisions_linear_bits (a b : ℕ) (hab : b ≤ a) :
    Euclid.divisions a b ≤ 2 * bitLength b := by sorry

end ANT.Ch4

end
