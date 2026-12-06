/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Example 6 5 12: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem zmod_pair_common_annihilator (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hd : 1 < Nat.gcd n₁ n₂) :
    (∀ a : ZMod n₁ × ZMod n₂,
      (n₁ * n₂ / Nat.gcd n₁ n₂) • a = 0 ∧ addOrderOf a ∣ n₁ * n₂ / Nat.gcd n₁ n₂) ∧
      ¬ IsAddCyclic (ZMod n₁ × ZMod n₂) := by sorry

end ANT.Ch6

end
