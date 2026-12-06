/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid

/-! # Notation 4 5 1: faithful source Euclid trace and bit-RAM contract. -/

@[expose] public section

open Asymptotics ANTLocal.IntRAM ANTLocal

namespace ANT.Ch4

/-- The source EEA(a,b) includes every row r_i,s_i,t_i through the final zero
remainder, rather than just the returned Bezout triple. -/
def EEA (a b : ℕ) : List Euclid.Row := Euclid.trace a b

theorem EEA_rows (a b : ℕ) : EEA a b = Euclid.trace a b := rfl

end ANT.Ch4

end
