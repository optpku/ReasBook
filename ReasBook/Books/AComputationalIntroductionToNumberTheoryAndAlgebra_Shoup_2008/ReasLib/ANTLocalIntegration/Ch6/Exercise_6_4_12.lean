/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Example_6_4_10
public import Mathlib.Algebra.Group.Pi.Lemmas

/-! # Exercise 6 4 12: source-faithful local Statement stage. -/

@[expose] public section

namespace ANT.Ch6

/-- Example6.44 is the sum of the one-generator maps of Example6.42, after
coordinate projections from the finite product of copies of the integers. -/
noncomputable abbrev tupleIntegerHom {G : Type*} [AddCommGroup G] {k : ℕ}
    (a : Fin k → G) : (Fin k → ℤ) →+ G :=
  integerLinearCombination a

theorem tupleIntegerHom_is_sum {G : Type*} [AddCommGroup G] {k : ℕ}
    (a : Fin k → G) (z : Fin k → ℤ) :
    tupleIntegerHom a z = ∑ i, zmultiplesHom G (a i) (z i) := by sorry

/-- Apply the integer-multiple map in each coordinate, then sum the resulting vector. -/
theorem tupleIntegerHom_is_composition {G : Type*} [AddCommGroup G] {k : ℕ}
    (a : Fin k → G) :
    tupleIntegerHom a =
      ({ toFun := fun v : Fin k → G => ∑ i, v i
         map_zero' := by simp
         map_add' := by intro x y; simp [Finset.sum_add_distrib] } : (Fin k → G) →+ G).comp
        (AddMonoidHom.piMap (fun i => zmultiplesHom G (a i))) :=
  sorry

end ANT.Ch6

end
