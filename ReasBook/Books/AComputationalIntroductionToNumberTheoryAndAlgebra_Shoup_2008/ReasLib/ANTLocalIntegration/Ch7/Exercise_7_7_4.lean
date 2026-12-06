/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Basic

/-! # Exercise 7 7 4: local Statement stage, source chapter7. -/

@[expose] public section

namespace ANT.Ch7

theorem finite_domain_subgroup_order_counts (D : Type*) [CommRing D] [IsDomain D]
    (G : Subgroup Dˣ) [Finite G] :
    (∀ d : ℕ, d ∣ Nat.card G →
      Nat.card {a : G // orderOf a ∣ d} ≤ d) ∧
    (∀ d : ℕ, d ∣ Nat.card G →
      Nat.card {a : G // orderOf a = d} = 0 ∨
        Nat.card {a : G // orderOf a = d} = d.totient) ∧
    (∀ d : ℕ, d ∣ Nat.card G → Nat.card {a : G // orderOf a = d} = d.totient) ∧
    IsCyclic G := by sorry

end ANT.Ch7

end
