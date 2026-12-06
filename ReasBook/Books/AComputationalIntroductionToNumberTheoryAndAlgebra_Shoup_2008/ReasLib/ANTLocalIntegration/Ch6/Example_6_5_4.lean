/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Example 6 5 4: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

theorem zmod_pair_generated (n₁ n₂ : ℕ) :
    AddSubgroup.closure {((1, 0) : ZMod n₁ × ZMod n₂), ((0, 1) : ZMod n₁ × ZMod n₂)} = ⊤ := by sorry

theorem coprime_zmod_pair_generator (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hcop : Nat.Coprime n₁ n₂) :
    AddSubgroup.zmultiples ((1, 1) : ZMod n₁ × ZMod n₂) = ⊤ := by sorry

theorem noncoprime_zmod_pair_not_cyclic (n₁ n₂ : ℕ) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hd : 1 < Nat.gcd n₁ n₂) : ¬ IsAddCyclic (ZMod n₁ × ZMod n₂) := by sorry

/-- The standard pair of generators produces the two desired modular coordinates. -/
theorem zmod_pair_coordinates (n₁ n₂ : ℕ) (z₁ z₂ : ℤ) :
    z₁ • ((1, 0) : ZMod n₁ × ZMod n₂) + z₂ • ((0, 1) : ZMod n₁ × ZMod n₂) =
      ((z₁ : ZMod n₁), (z₂ : ZMod n₂)) :=
  sorry

/-- When the moduli share a nontrivial divisor, no cyclic subgroup contains both coordinates. -/
theorem noncoprime_zmod_pair_not_both_in_zmultiples (n₁ n₂ : ℕ)
    (hd : 1 < Nat.gcd n₁ n₂) (b : ZMod n₁ × ZMod n₂) :
    ¬ (((1, 0) : ZMod n₁ × ZMod n₂) ∈ AddSubgroup.zmultiples b ∧
      ((0, 1) : ZMod n₁ × ZMod n₂) ∈ AddSubgroup.zmultiples b) :=
  sorry

end ANT.Ch6

end
