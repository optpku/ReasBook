/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Example 6 5 6: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem image_in_zmod_classification (n : ℕ) (hn : 0 < n) (m : ℤ) :
    Nonempty (integerImage (G := ZMod n) m ≃+ ZMod (n / Nat.gcd m.natAbs n)) ∧
      IsAddCyclic (integerImage (G := ZMod n) m) ∧
      Nat.card (integerImage (G := ZMod n) m) = n / Nat.gcd m.natAbs n := by sorry

end ANT.Ch6

end
