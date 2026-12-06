/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Example6.1.11 (textbook6.11): the Dirichlet unit group.
Canonical Units of ArithmeticFunction K supply the inherited commutative group.
The first theorem identifies its underlying functions with f(1)≠0, so this is
the source group, rather than an arbitrary chosen group structure on a set.
The old auxiliary import fails on an obsolete #check; it is left untouched. -/

@[expose] public section

namespace ANT.Ch6

/-- Arithmetic functions with nonzero value at1 are exactly Dirichlet units. -/
theorem dirichlet_unit_characterization (K : Type*) [Field K] (f : ArithmeticFunction K) :
    (∃ u : (ArithmeticFunction K)ˣ, (u : ArithmeticFunction K) = f) ↔ f 1 ≠ 0 := by sorry

/-- The identity is I, equal to1 at1 and to0 elsewhere. -/
theorem dirichlet_unit_identity (K : Type*) [Field K] (n : ℕ) :
    ((1 : (ArithmeticFunction K)ˣ) : ArithmeticFunction K) n = if n = 1 then 1 else 0 := by sorry

/-- The group law is commutative and inverse multiplication gives I. -/
theorem dirichlet_unit_group_laws (K : Type*) [Field K] (f g : (ArithmeticFunction K)ˣ) :
    f * g = g * f ∧ f * f⁻¹ = 1 := ⟨mul_comm f g, mul_inv_cancel f⟩

/-- The concrete inverse from Exercise2.54 is the inverse of the unit. -/
theorem dirichlet_unit_inverse (K : Type*) [Field K] (f : (ArithmeticFunction K)ˣ)
    (hf : (f : ArithmeticFunction K) 1 ≠ 0) :
    ((f⁻¹ : (ArithmeticFunction K)ˣ) : ArithmeticFunction K) =
      ArithmeticFunction.dirichletInverse (f : ArithmeticFunction K) (invertibleOfNonzero hf) := by sorry

end ANT.Ch6

end
