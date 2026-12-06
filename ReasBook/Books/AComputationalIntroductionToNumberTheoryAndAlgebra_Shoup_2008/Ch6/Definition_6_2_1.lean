/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_2_1_Closure
public import Mathlib.Algebra.Group.Subgroup.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Algebra.Subgroup.ClosureCriterion

/-!
# Definition 6.2.1: subgroups of an abelian group

Shoup, Definition 6.5 (labelled Definition 6.2.1 here), §6.2. Let `G` be an abelian group and
`H : Set G` a non-empty subset such that (i) `a + b ∈ H` for all `a, b ∈ H` and (ii) `-a ∈ H` for
all `a ∈ H`. Then `H` is called a subgroup of `G`.

The set-level reading "`H` is a subgroup of `G`" is owned by `Ch6.IsAddSubgroupClosure` (together
with the bundled witness `Ch6.addSubgroupOfClosure`) in `Ch6.Exercise_6_2_1_Closure`. Its
characterizing criterion is owned by
`ReasLib.AddSubgroup.isAddSubgroupClosure_iff_add_neg_closed` in
`ReasLib.Algebra.Subgroup.ClosureCriterion`; this file records the source-facing bridge to it.
-/

@[expose] public section

universe u

namespace Ch6

variable {G : Type u}

/- Definition 6.2.1 (1): Definition 6.5. Let `G` be an abelian group, and let `H` be a non-empty
subset of `G` such that (i) `a + b ∈ H` for all `a, b ∈ H`, and (ii) `-a ∈ H` for all `a ∈ H`.
Then `H` is a subgroup of `G`. This is the additive criterion for the set-level owner
`Ch6.IsAddSubgroupClosure`. -/
#check @ReasLib.AddSubgroup.isAddSubgroupClosure_iff_add_neg_closed

/- Definition 6.2.1 (companion): Definition 6.5, construction direction. For a non-empty subset
`H` of an abelian group `G` closed under addition (i) and under negation (ii), `H` is the carrier
of a bundled subgroup, i.e. `Ch6.addSubgroupOfClosure` applies to it. -/
#check @ReasLib.AddSubgroup.isAddSubgroupClosure_of_add_neg_closed

/-- The exact subgroup criterion, available under the chapter namespace. -/
theorem isAddSubgroupClosure_iff_add_neg_closed [AddCommGroup G] (H : Set G) (hne : H.Nonempty) :
    IsAddSubgroupClosure H ↔
      ((∀ a b : G, a ∈ H → b ∈ H → a + b ∈ H) ∧ ∀ a : G, a ∈ H → -a ∈ H) :=
  ReasLib.AddSubgroup.isAddSubgroupClosure_iff_add_neg_closed H hne

theorem isAddSubgroupClosure_of_add_neg_closed [AddCommGroup G] {H : Set G}
    (hne : H.Nonempty) (hadd : ∀ a b : G, a ∈ H → b ∈ H → a + b ∈ H)
    (hneg : ∀ a : G, a ∈ H → -a ∈ H) : IsAddSubgroupClosure H :=
  ReasLib.AddSubgroup.isAddSubgroupClosure_of_add_neg_closed hne hadd hneg

end Ch6

/-! Reused canonical anchors for this definition. -/

-- `Ch6.IsAddSubgroupClosure` is the set-level owner of "`H` is a subgroup of `G`"
#check @Ch6.IsAddSubgroupClosure
-- `Ch6.addSubgroupOfClosure` is the bundled witness produced by the criterion
#check @Ch6.addSubgroupOfClosure
#check @AddSubgroup.ofSub
#check @AddSubgroup.add_mem
#check @AddSubgroup.neg_mem
#check @ReasLib.Subgroup.subgroup_iff_mul_inv_closed

end
