/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_2_1_Closure
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Subgroup closure criteria

For a nonempty subset `H` of an abelian group, `H` is the carrier of a subgroup exactly when it is
closed under addition and under negation. The multiplicative rendering likewise characterizes
nonempty subsets that are carriers of subgroups by closure under multiplication and inversion.
-/

@[expose] public section

universe u

namespace ReasLib

namespace AddSubgroup

variable {G : Type u}

/-- For a nonempty subset `H ⊆ G` of an abelian group `G`, `H` is the carrier of an additive
subgroup if and only if `a + b ∈ H` and `-a ∈ H` whenever `a, b ∈ H`. -/
theorem isAddSubgroupClosure_iff_add_neg_closed [AddCommGroup G] (H : Set G) (hne : H.Nonempty) :
    Ch6.IsAddSubgroupClosure H ↔
      ((∀ a b : G, a ∈ H → b ∈ H → a + b ∈ H) ∧ ∀ a : G, a ∈ H → -a ∈ H) :=
  sorry

/-- A nonempty subset `H ⊆ G` of an abelian group `G` closed under addition and negation is the
carrier of an additive subgroup. -/
theorem isAddSubgroupClosure_of_add_neg_closed [AddCommGroup G] {H : Set G}
    (hne : H.Nonempty) (hadd : ∀ a b : G, a ∈ H → b ∈ H → a + b ∈ H)
    (hneg : ∀ a : G, a ∈ H → -a ∈ H) : Ch6.IsAddSubgroupClosure H :=
  sorry

end AddSubgroup

namespace Subgroup

/-- For a nonempty subset `H ⊆ G` of an abelian group `G`, `H` is the carrier of a subgroup if and
only if `a * b ∈ H` and `a⁻¹ ∈ H` whenever `a, b ∈ H`. -/
theorem subgroup_iff_mul_inv_closed {G : Type u} [CommGroup G] {H : Set G} (hne : H.Nonempty) :
    (∃ K : Subgroup G, (K : Set G) = H) ↔
      ((∀ a b : G, a ∈ H → b ∈ H → a * b ∈ H) ∧ ∀ a : G, a ∈ H → a⁻¹ ∈ H) :=
  sorry

end Subgroup

end ReasLib

end
