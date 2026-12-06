/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_2_1

/-!
# Remark 6.2.1: verbal form of the subgroup criterion

Shoup, Remark after Definition 6.5, §6.2. A non-empty subset `H` of the abelian group `G` is a
subgroup of `G` exactly when it is closed under the group operation and under taking inverses.
This restates the criterion of Definition 6.2.1 (`Ch6.isAddSubgroupClosure_iff_add_neg_closed`)
in the source's additive notation.
-/

@[expose] public section

universe u

namespace Ch6

variable {G : Type u}

/-! Auxiliary producer (not the labeled item): for a non-empty subset `H` of an abelian group `G`
closed under addition (`a + b ∈ H` for `a, b ∈ H`) and under negation (`-a ∈ H` for `a ∈ H`),
the bundled subgroup `Ch6.addSubgroupOfClosure` has carrier exactly `H`. -/
theorem addSubgroupOfClosure_coe_eq_of_add_neg_closed [AddCommGroup G] {H : Set G}
    (hne : H.Nonempty) (hadd : ∀ a b : G, a ∈ H → b ∈ H → a + b ∈ H)
    (hneg : ∀ a : G, a ∈ H → -a ∈ H) :
    (addSubgroupOfClosure (isAddSubgroupClosure_of_add_neg_closed hne hadd hneg) : Set G) = H :=
  sorry

end Ch6

/-! Remark 6.2.1: in words, for a non-empty `H : Set G` in an abelian group `G` (`AddCommGroup G`),
`H` is a subgroup of `G` (`Ch6.IsAddSubgroupClosure H`) if and only if `H` is closed under the
group operation (`a + b ∈ H` for `a, b ∈ H`) and under taking inverses (`-a ∈ H` for `a ∈ H`).
This is exactly the criterion of Definition 6.2.1. -/

#check @Ch6.isAddSubgroupClosure_iff_add_neg_closed
#check @AddSubgroup.add_mem
#check @AddSubgroup.neg_mem

end
