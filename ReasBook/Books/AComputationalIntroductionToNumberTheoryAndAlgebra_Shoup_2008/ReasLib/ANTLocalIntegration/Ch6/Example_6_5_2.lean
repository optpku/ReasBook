/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Example 6 5 2: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem zmod_generator_one (n : ℕ) (hn : 0 < n) :
    AddSubgroup.zmultiples (1 : ZMod n) = ⊤ := by sorry

theorem zmod_generated_cast (n : ℕ) (hn : 0 < n) (m : ℤ) :
    AddSubgroup.zmultiples (m : ZMod n) = integerImage (G := ZMod n) m := by sorry

theorem zmod_cast_order (n : ℕ) (hn : 0 < n) (m : ℤ) :
    addOrderOf (m : ZMod n) = n / Nat.gcd m.natAbs n := by sorry

theorem zmod_cast_generator (n : ℕ) (hn : 0 < n) (m : ℤ) :
    AddSubgroup.zmultiples (m : ZMod n) = ⊤ ↔ Nat.Coprime m.natAbs n := by sorry

theorem zmod_number_generators (n : ℕ) (hn : 0 < n) :
    Nat.card {a : ZMod n // AddSubgroup.zmultiples a = ⊤} = n.totient := by sorry

end ANT.Ch6

end
