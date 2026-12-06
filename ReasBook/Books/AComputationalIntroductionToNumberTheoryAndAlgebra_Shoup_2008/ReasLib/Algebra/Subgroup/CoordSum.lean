/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.NoncommPiCoprod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Subgroup.FinsetSum

/-!
# The coordinate sum of an ordered family of additive subgroups

For an additive commutative group `G` and an ordered family of additive subgroups
`H : Fin k → AddSubgroup G`, the coordinate sum `coordSum H` is the additive homomorphism
`((i : Fin k) → H i) →+ G` sending a family of elements to the sum of its coordinates. Its image
is the finite subgroup sum `finsetSum H Finset.univ`, equivalently the lattice supremum
`⨆ i, H i`.
-/

public section

universe u

namespace AddSubgroup

variable {G : Type u} [AddCommGroup G]

/-- The coordinate-sum homomorphism `((i : Fin k) → H i) →+ G` sending a family `a` of elements of
the subgroups `H i` to the sum `∑ i, a i` of its coordinates. -/
noncomputable def coordSum {k : ℕ} (H : Fin k → AddSubgroup G) : ((i : Fin k) → H i) →+ G :=
  AddSubgroup.noncommPiCoprod (fun _ _ _ x y _ _ ↦ AddCommute.all x y)

/-- The coordinate-sum homomorphism sends a family `a` to the finite sum `∑ i, a i` of its
coordinates. -/
theorem coordSum_apply {k : ℕ} (H : Fin k → AddSubgroup G) (a : (i : Fin k) → H i) :
    coordSum H a = Finset.univ.sum (fun i ↦ (a i : G)) :=
  sorry

/-- The coordinate sum of a family supported at a single coordinate `i` with value `y` is that
value: `coordSum H (Pi.single i y) = y`. -/
theorem coordSum_single {k : ℕ} (H : Fin k → AddSubgroup G) (i : Fin k) (y : H i) :
    coordSum H (Pi.single i y) = (y : G) :=
  sorry

/-- The image of the coordinate-sum homomorphism is the finite subgroup sum
`finsetSum H Finset.univ`. -/
theorem coordSum_range {k : ℕ} (H : Fin k → AddSubgroup G) :
    (coordSum H).range = finsetSum H Finset.univ :=
  sorry

/-- The image of the coordinate-sum homomorphism is the lattice supremum `⨆ i, H i`. -/
theorem coordSum_range_eq_iSup {k : ℕ} (H : Fin k → AddSubgroup G) :
    (coordSum H).range = ⨆ i, H i :=
  sorry

end AddSubgroup

end
