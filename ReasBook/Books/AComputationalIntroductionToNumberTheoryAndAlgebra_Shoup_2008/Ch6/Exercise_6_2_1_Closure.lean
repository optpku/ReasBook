/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.GroupTheory.OrderOfElement

/-!
# Subgroup closure criteria for a subset of an additive group

Shoup, §6.2 (Exercise 6.7, labelled Exercise 6.2.1 here). For an additive group `G` and a subset
`S : Set G`, the source's phrase "`S` is a subgroup of `G`" is the statement that `S` is exactly the
carrier of some bundled subgroup. This module owns that notion as the unbundled `Prop` predicate
`Ch6.IsAddSubgroupClosure` together with the companion API used to construct and consume it:

* `isAddSubgroupClosure_def`: the defining unfolding into `∃ K : AddSubgroup G, ↑K = S`;
* `isAddSubgroupClosure_iff_sub_closed`: the elementary difference-closure criterion
  `a - b ∈ S` (the two directions are carried by `AddSubgroup.ofSub` and `AddSubgroup.sub_mem`);
* `addSubgroupOfClosure` and its `coe_`/`mem_` spec: the canonical bundled witness of a closed set;
* `isAddSubgroupClosure_of_le`, `isAddSubgroupClosure_iff_closure_eq`: the view through
  `AddSubgroup.closure` (`closure S = S`);
* `isAddSubgroupClosure_of_finite_add_closed`: the finite additive-closure criterion, whose intended
  proof uses `AddSubgroup.closure_toAddSubmonoid_of_finite` inside a finite additive group.

The ambient assumptions are as weak as mathlib supports: the difference-closure and closure views
need only `AddGroup G`, while the finite additive-closure criterion needs `[Finite G]` because the
finite engine `AddSubgroup.closure_toAddSubmonoid_of_finite` is stated there. Commutativity is not
used anywhere in this module; the target `Ch6/Exercise_6_2_1.lean` restores the source's
`[AddCommGroup]` for the ambient abelian-group setting.
-/

@[expose] public section

universe u

namespace Ch6

/-- Definition-side owner for Exercise 6.2.1: a subset `S` of an additive group `G` *is a subgroup*
when it is exactly the carrier of some bundled subgroup `K : AddSubgroup G`, i.e.
`∃ K : AddSubgroup G, ↑K = S`. This `Prop` records the source's "`S` (with the inherited
operations) is a subgroup of `G`"; the constructed witness is exposed separately through
`Ch6.addSubgroupOfClosure`. -/
def IsAddSubgroupClosure {G : Type u} [AddGroup G] (S : Set G) : Prop :=
  ∃ K : AddSubgroup G, ↑K = S

/-- The defining unfolding of `Ch6.IsAddSubgroupClosure`: a subset is a subgroup exactly when it is
the carrier of some bundled subgroup. -/
theorem isAddSubgroupClosure_def {G : Type u} [AddGroup G] (S : Set G) :
    IsAddSubgroupClosure S ↔ ∃ K : AddSubgroup G, ↑K = S :=
  sorry

/-- Exercise 6.2.1 (a) in foundation form: for a nonempty subset `S` of an additive group `G`, `S`
is a subgroup of `G` if and only if `S` is closed under the group difference, `a - b ∈ S` for all
`a, b ∈ S`. The forward direction is `AddSubgroup.sub_mem`; the reverse direction builds the
subgroup with `AddSubgroup.ofSub`. Only `AddGroup G` is needed; commutativity plays no role. -/
theorem isAddSubgroupClosure_iff_sub_closed {G : Type u} [AddGroup G] (S : Set G) :
    S.Nonempty → (IsAddSubgroupClosure S ↔ ∀ a b : G, a ∈ S → b ∈ S → a - b ∈ S) :=
  sorry

/-- The canonical bundled producer of `Ch6.IsAddSubgroupClosure`: given a proof that a subset `S` is
a subgroup, `Ch6.addSubgroupOfClosure h` is a bundled `AddSubgroup G` whose carrier is `S`, as
recorded by `Ch6.coe_addSubgroupOfClosure` and `Ch6.mem_addSubgroupOfClosure_iff`. -/
noncomputable def addSubgroupOfClosure {G : Type u} [AddGroup G] {S : Set G}
    (h : IsAddSubgroupClosure S) : AddSubgroup G :=
  Classical.choose h

/-- Spec of `Ch6.addSubgroupOfClosure`: the subgroup it produces has carrier exactly the original
subset `S`. -/
theorem coe_addSubgroupOfClosure {G : Type u} [AddGroup G] {S : Set G}
    (h : IsAddSubgroupClosure S) : (addSubgroupOfClosure h : Set G) = S :=
  sorry

/-- Membership API for `Ch6.addSubgroupOfClosure`: an element lies in the constructed subgroup
exactly when it lies in the original subset `S`. -/
theorem mem_addSubgroupOfClosure_iff {G : Type u} [AddGroup G] {S : Set G}
    (h : IsAddSubgroupClosure S) (x : G) : x ∈ addSubgroupOfClosure h ↔ x ∈ S :=
  sorry

/-- General construction lemma for `Ch6.IsAddSubgroupClosure`: if a subset `S` is contained in a
subgroup `K` which is itself contained in `AddSubgroup.closure S`, then `S` is a subgroup. The
witness is `K`, via `AddSubgroup.closure_eq_of_le`. -/
theorem isAddSubgroupClosure_of_le {G : Type u} [AddGroup G] {S : Set G} {K : AddSubgroup G}
    (hSK : S ⊆ K) (hK : K ≤ AddSubgroup.closure S) : IsAddSubgroupClosure S :=
  sorry

/-- Canonical closure view of Exercise 6.2.1: a subset `S` of an additive group is a subgroup
exactly when it is closed under taking the subgroup it generates, `AddSubgroup.closure S = S`. -/
theorem isAddSubgroupClosure_iff_closure_eq {G : Type u} [AddGroup G] (S : Set G) :
    IsAddSubgroupClosure S ↔ AddSubgroup.closure S = S :=
  sorry

/-- Exercise 6.2.1 (b) in foundation form: a finite subset `S` of an additive group `G` that is
closed under addition is a subgroup of `G`. The intended proof turns additive closure into group
closure through the finite engine `AddSubgroup.closure_toAddSubmonoid_of_finite`, which is why the
ambient hypothesis is `[Finite G]` rather than just `AddGroup G`. -/
theorem isAddSubgroupClosure_of_finite_add_closed {G : Type u} [AddGroup G] [Finite G] {S : Set G}
    (hadd : ∀ a b : G, a ∈ S → b ∈ S → a + b ∈ S) : IsAddSubgroupClosure S :=
  sorry

end Ch6

end
