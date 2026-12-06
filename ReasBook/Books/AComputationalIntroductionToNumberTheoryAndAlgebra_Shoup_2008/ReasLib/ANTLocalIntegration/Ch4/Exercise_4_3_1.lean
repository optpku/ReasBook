/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.List.OfFn
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Theorem_4_3_1

/-! # Exercise 4 3 1: faithful source §§4.3/4.5; actual encoded RAM executions for runtime claims. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

/-- One EEA(n,a) trace gives d at its last positive row; the terminal zero
row gives a/d and n/d, and the previous t coefficient gives the reduced inverse. -/
theorem single_EEA_linear_congruence_data (n a : ℕ) (hn : 0 < n) (ha : a < n) :
    let lam := Euclid.divisions n a
    let d := Nat.gcd a n
    (Euclid.r n a lam = d) ∧
    (Euclid.s n a (lam + 1)).natAbs = a / d ∧
    (Euclid.t n a (lam + 1)).natAbs = n / d ∧
    Int.ModEq (n / d) ((a / d : ℕ) * Euclid.t n a lam) 1 := by sorry

end ANT.Ch4

end
