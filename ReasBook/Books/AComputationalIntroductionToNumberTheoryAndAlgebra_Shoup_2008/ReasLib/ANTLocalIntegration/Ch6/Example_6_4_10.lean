/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_5_1
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Integer linear combinations in an abelian group

The Job entry repeats textbook Example 6.42. The intervening Example 6.44 on PDF page 162
generalizes it to the map from `ℤ^k` given by a fixed list of group elements. Both maps are
represented below.
-/

@[expose] public section

namespace ANT.Ch6

/-- The integer scalar map of textbook Example6.42 is the canonical homomorphism. -/
theorem integer_multiple_hom {G : Type*} [AddCommGroup G] (a : G) (z z' : ℤ) :
    zmultiplesHom G a z = z • a ∧
      zmultiplesHom G a (z + z') = zmultiplesHom G a z + zmultiplesHom G a z' := by sorry

open scoped BigOperators

/-- The homomorphism of textbook Example 6.44 sends a vector to its integer linear combination. -/
noncomputable def integerLinearCombination {G : Type*} [AddCommGroup G] {k : ℕ}
    (a : Fin k → G) : (Fin k → ℤ) →+ G where
  toFun z := ∑ i, z i • a i
  map_zero' := by simp
  map_add' z z' := by
    simp [add_zsmul, Finset.sum_add_distrib]

theorem integerLinearCombination_apply {G : Type*} [AddCommGroup G] {k : ℕ}
    (a : Fin k → G) (z : Fin k → ℤ) :
    integerLinearCombination a z = ∑ i, z i • a i :=
  rfl

end ANT.Ch6

end
