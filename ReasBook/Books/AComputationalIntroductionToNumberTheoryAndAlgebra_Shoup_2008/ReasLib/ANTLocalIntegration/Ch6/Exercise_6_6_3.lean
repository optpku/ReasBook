/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.Data.ZMod.QuotientGroup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1

/-! # Exercise 6 6 3: source-faithful local Statement stage.
Proof obligations may remain `sorry`; no proof completion is asserted. -/

@[expose] public section

namespace ANT.Ch6

/-- The two consequences of the fundamental theorem requested in Exercise6.48:
Theorem6.41 (exponent attained) and Theorem6.42 (Cauchy's theorem). -/
theorem fundamental_theorem_consequences (G : Type*) [AddCommGroup G] [Finite G] :
    (∃ a : G, addOrderOf a = AddMonoid.exponent G) ∧
      (IsAddCyclic G ↔ Nat.card G = AddMonoid.exponent G) ∧
      (∀ p : ℕ, Nat.Prime p → p ∣ Nat.card G → ∃ a : G, addOrderOf a = p) := by sorry

/-- A finite subgroup witnesses attainment of any positive exponent. -/
theorem exponent_attained_in_finite_subgroup (G : Type*) [AddCommGroup G]
    (hm : AddMonoid.exponent G ≠ 0) :
    ∃ H : AddSubgroup G, Finite H ∧ AddMonoid.exponent H = AddMonoid.exponent G :=
  sorry

theorem fundamental_theorem_exponent_attained (G : Type*) [AddCommGroup G]
    (hm : AddMonoid.exponent G ≠ 0) :
    ∃ a : G, addOrderOf a = AddMonoid.exponent G :=
  sorry

end ANT.Ch6

end
