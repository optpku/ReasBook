/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Example 6 5 5: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem coprime_zmod_pair_isomorphism (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hcop : Nat.Coprime n₁ n₂) :
    Nonempty ((ZMod n₁ × ZMod n₂) ≃+ ZMod (n₁ * n₂)) ∧
      IsAddCyclic (ZMod n₁ × ZMod n₂) := by sorry

end ANT.Ch6

end
