/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.RingTheory.RootsOfUnity.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Notation_6_2_2

/-!
# Example 6.2.2: power-subgroup and two-torsion comparisons

Reusable bridges for Shoup, §6.2 (`Example 6.2.2`): the square subgroup `Subgroup.square G`
coincides with the range `G^2 = powSubgroup 2` of the squaring map, and the two-torsion subgroup
`G{2} = powKernel 2` coincides with mathlib's subgroup of second roots of unity. The source's
`{[±1]}` is the image of `rootsOfUnity 2 R` under the unit coercion.
-/

public section

universe u

namespace Ch6

/-- The carrier of the square subgroup `G^2 = Subgroup.square G` is exactly the image
`{β ^ 2 : β ∈ G}` of the squaring map. -/
theorem square_coe_eq_image {G : Type u} [CommGroup G] :
    ((Subgroup.square G : Subgroup G) : Set G) = Set.range (fun g : G ↦ g ^ 2) :=
  sorry

/-- The canonical square subgroup `Subgroup.square G` coincides with the project's `m`-th power
subgroup `G^m` at `m = 2`. -/
theorem square_eq_powSubgroup_two {G : Type u} [CommGroup G] :
    Subgroup.square G = (powSubgroup (2 : ℤ) : Subgroup G) :=
  sorry

/-- The `m`-torsion subgroup `G{m}` at `m = 2` is mathlib's subgroup of second roots of unity. -/
theorem powKernel_two_eq_rootsOfUnity {R : Type u} [CommRing R] :
    (powKernel (2 : ℤ) : Subgroup Rˣ) = rootsOfUnity 2 R :=
  sorry

/-- The unit values of the two-torsion subgroup `G{2}` are precisely `1` and `-1`. -/
theorem powKernel_two_coe {R : Type u} [CommRing R] [NoZeroDivisors R] :
    ((powKernel (2 : ℤ) : Subgroup Rˣ) : Set Rˣ) = {x : Rˣ | (x : R) = 1 ∨ (x : R) = -1} :=
  sorry

end Ch6

end
