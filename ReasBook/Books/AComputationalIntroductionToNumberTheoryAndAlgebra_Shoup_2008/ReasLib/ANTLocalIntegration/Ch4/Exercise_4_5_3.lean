/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.Euclid
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.List.OfFn

/-! # Exercise 4 5 3: faithful source §§4.3/4.5; actual encoded RAM executions for runtime claims. -/

@[expose] public section

open ANTLocal ANTLocal.IntRAM

namespace ANT.Ch4

theorem nonsquare_root_construction (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) :
    (∀ gamma : (ZMod p)ˣ, ¬ IsSquare gamma → (gamma ^ ((p - 1) / 4)) ^ 2 = -1) ∧
    Nat.card {gamma : (ZMod p)ˣ // IsSquare gamma} = (p - 1) / 2 ∧
    Nat.card {gamma : (ZMod p)ˣ // ¬ IsSquare gamma} = (p - 1) / 2 := by sorry

end ANT.Ch4

end
