/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid

/-! # Example 4 2 1: faithful source Euclid trace and bit-RAM contract. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch4

/-- The JSON ends before the table; the complete table is restored from
textbook Example4.2 (MD5045ff, p79). -/
theorem extended_euclid_example_100_35 :
    Euclid.trace 100 35 =
      [⟨100, 1, 0⟩, ⟨35, 0, 1⟩, ⟨30, 1, -2⟩, ⟨5, -1, 3⟩, ⟨0, 7, -20⟩] ∧
    Euclid.q 100 35 1 = 2 ∧ Euclid.q 100 35 2 = 1 ∧ Euclid.q 100 35 3 = 6 ∧
    (5 : ℤ) = -100 + 3 * 35 := by sorry

end ANT.Ch4

end
