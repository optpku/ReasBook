/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Notation_4_5_1

/-! # Notation 4 6 1: faithful source Euclid trace and bit-RAM contract. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch4

/-- Same recalled EEA notation, referring to the existing source owner. -/
theorem recalled_EEA_trace (a b : ℕ) (hab : b ≤ a) :
    EEA a b = Euclid.trace a b ∧ (EEA a b).length = Euclid.divisions a b + 2 := by sorry

end ANT.Ch4

end
