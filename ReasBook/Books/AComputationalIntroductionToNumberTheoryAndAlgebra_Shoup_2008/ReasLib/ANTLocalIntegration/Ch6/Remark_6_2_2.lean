/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_2_1

/-!
# Remark 6.2.2: the trivial subgroups of an abelian group

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 150.



The two trivial subgroups are the canonical lattice elements `⊤` and `⊥` of `AddSubgroup G`; their
carriers are `Set.univ` and `{0}` by `AddSubgroup.coe_top` and `AddSubgroup.coe_bot`. The general
criterion alluded to by the remark is `Ch6.isAddSubgroupClosure_iff_add_neg_closed`, which shows
that both canonical examples satisfy the subgroup conditions.
-/

@[expose] public section

universe u

namespace Ch6

-- Remark 6.2.2: the whole group `G` is the top additive subgroup `⊤ : AddSubgroup G`.
#check @AddSubgroup.coe_top
#check @AddSubgroup.mem_top

-- Remark 6.2.2: the singleton `{0_G}` is the bottom additive subgroup `⊥ : AddSubgroup G`.
#check @AddSubgroup.coe_bot
#check @AddSubgroup.mem_bot

-- Remark 6.2.2: the general criterion for finding (non-trivial) subgroups.
#check @Ch6.isAddSubgroupClosure_iff_add_neg_closed

/-- Remark 6.2.2 (1): for an abelian group `G`, the whole subset `G` is a subgroup, namely the
carrier of the top additive subgroup `⊤ : AddSubgroup G`. -/
theorem IsAddSubgroupClosure.univ {G : Type u} [AddGroup G] :
    IsAddSubgroupClosure (Set.univ : Set G) := ⟨⊤, AddSubgroup.coe_top⟩

/-- Remark 6.2.2 (2): for an abelian group `G`, the singleton `{0_G}` is a subgroup, namely the
carrier of the bottom additive subgroup `⊥ : AddSubgroup G`. -/
theorem IsAddSubgroupClosure.zero {G : Type u} [AddGroup G] :
    IsAddSubgroupClosure ({0} : Set G) := ⟨⊥, AddSubgroup.coe_bot⟩

end Ch6

end
