/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_1_11
public import Mathlib.Algebra.Group.Subgroup.Basic

/-! # Example6.2.9 (textbook6.28): multiplicative arithmetic functions form a
subgroup of the Dirichlet unit group, over the source coefficient field ℝ (and,
more generally, any field). The inverse closure is a proof obligation, not an
assumed property of an arbitrary subset. -/

@[expose] public section

namespace ANT.Ch6

noncomputable def multiplicativeDirichletSubgroup (K : Type*) [Field K] :
    Subgroup ((ArithmeticFunction K)ˣ) where
  carrier := {f | (f : ArithmeticFunction K).IsMultiplicative}
  one_mem' := by sorry
  mul_mem' := by sorry
  inv_mem' := by sorry

theorem multiplicativeDirichletSubgroup_mem (K : Type*) [Field K]
    (f : (ArithmeticFunction K)ˣ) :
    f ∈ multiplicativeDirichletSubgroup K ↔ (f : ArithmeticFunction K).IsMultiplicative := by
  rfl

end ANT.Ch6

end
