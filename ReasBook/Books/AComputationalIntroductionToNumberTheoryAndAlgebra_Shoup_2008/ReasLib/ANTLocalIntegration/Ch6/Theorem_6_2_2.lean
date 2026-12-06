/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_5_6_Multiples
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_2_1
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Theorem 6.2.2 (Shoup Theorem 6.7): the set `mG` of scalar multiples is a subgroup

For an abelian group `G` and an integer `m`, the set `mG := {m·a : a ∈ G}` is the subgroup
of `G`, realized concretely by the range of the additive scalar endomorphism
`zsmulAddGroupHom m`, bundled as `Ch6.scalarMultipleRange G m : AddSubgroup G`. The labeled
theorem records the source's set-level subgroup claim through `Ch6.IsAddSubgroupClosure`, and the
set-builder reading is recovered by `Ch6.mem_scalarMultipleRange` and `Ch6.scalarMultipleRange_coe`.
-/

public section

universe u

namespace Ch6

/-- Theorem 6.2.2. Let `G` be an abelian group and `m` an integer. Then
`mG := {m·a : a ∈ G}` is a subgroup of `G`, i.e. the subset
`{x : G | ∃ a : G, m • a = x}` is the carrier of a bundled subgroup, realized concretely by
`scalarMultipleRange G m`. -/
theorem isAddSubgroupClosure_scalarMultipleRange (G : Type u) [AddCommGroup G] (m : ℤ) :
    IsAddSubgroupClosure {x : G | ∃ a : G, m • a = x} :=
  ⟨(zsmulAddGroupHom m).range, rfl⟩

end Ch6

end

-- Canonical owners and bridges for `mG := {m·a : a ∈ G}`: the bundled subgroup, its membership
-- and carrier views, the closed-set owner of Definition 6.2.1, and the scalar endomorphism.
#check @Ch6.scalarMultipleRange
#check @Ch6.mem_scalarMultipleRange
#check @Ch6.scalarMultipleRange_coe
#check @Ch6.IsAddSubgroupClosure
#check @Ch6.addSubgroupOfClosure
#check @AddMonoidHom.range
#check @zsmulAddGroupHom
