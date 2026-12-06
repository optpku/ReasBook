/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Subgroup.ClosureCriterion
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Notation 6.2.1: multiplicative groups

For an abelian group written multiplicatively, a non-empty subset `H` is the carrier of a subgroup
exactly when it is closed under multiplication and under inversion. The criterion is owned by
`ReasLib.Subgroup.subgroup_iff_mul_inv_closed` in `ReasLib.Algebra.Subgroup.ClosureCriterion`.
-/

@[expose] public section

section

/-! Notation 6.2.1: canonical-API checks for the subgroup multiplication and inversion criterion
and the subgroup multiplication and inversion laws. -/

/-- Notation 6.2.1: multiplicative rendering of Definition 6.2.1. For a non-empty subset `H` of a
commutative group `G`, `H` is the carrier of a bundled `Subgroup G` if and only if `a * b ∈ H`
for all `a, b ∈ H` and `a⁻¹ ∈ H` for all `a ∈ H`. -/
theorem notation_6_2_1_subgroup_iff_mul_inv_closed {G : Type*} [CommGroup G] {H : Set G}
    (hne : H.Nonempty) :
    (∃ K : Subgroup G, (K : Set G) = H) ↔
      (∀ a b : G, a ∈ H → b ∈ H → a * b ∈ H) ∧ ∀ a ∈ H, a⁻¹ ∈ H :=
  ReasLib.Subgroup.subgroup_iff_mul_inv_closed hne

#check @Subgroup.mul_mem
#check @Subgroup.inv_mem

end

end
