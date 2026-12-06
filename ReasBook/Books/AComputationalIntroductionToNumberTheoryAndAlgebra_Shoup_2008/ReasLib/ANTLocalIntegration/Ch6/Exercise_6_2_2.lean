/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_2_1_Closure
public import Mathlib.Algebra.Group.Subgroup.Map

/-!
# Exercise 6.2.2: a subgroup of a subgroup, viewed in the ambient group

Shoup, Exercise 6.9 (labelled Exercise 6.2.2 here), §6.2 *Subgroups*. Let `G` be an abelian group
and let `H ≤ G` be a subgroup. For a subset `K` of the carrier of `H`, the source asserts:

> `K ⊆ H` is a subgroup of `G` if and only if `K` is a subgroup of `H`.

The two sides live at different types. The phrase "`K` is a subgroup of `G`" is formalised on the
`G`-side as `Ch6.IsAddSubgroupClosure (H.subtype '' K)`, the image of `K` under the subtype
inclusion, while "`K` is a subgroup of `H`" is `Ch6.IsAddSubgroupClosure K`; both use the
pre-existing §6.2 owner from `Ch6.Exercise_6_2_1_Closure`. The bundled counterparts on
`AddSubgroup` objects are recorded by `exercise_6_2_2_map`, `exercise_6_2_2_comap` (using
`AddSubgroup.map_subgroupOf_eq_of_le`) and the membership bridge `exercise_6_2_2_mem`.
The ambient hypothesis is the source's abelian group `AddCommGroup G`.
-/

public section

universe u

namespace Ch6

/-- Exercise 6.2.2: if `H` is a subgroup of an abelian additive group `G`, then a set `K ⊆ H` is a
subgroup of `G` if and only if `K` is a subgroup of `H`. The subset `K` is a set on the carrier of
`H`, and its reading in the ambient group is the image `H.subtype '' K` under the subtype
inclusion. Both sides use the set-level closure owner `Ch6.IsAddSubgroupClosure`, at `G` and on the
carrier of `H` respectively. -/
theorem exercise_6_2_2 {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (K : Set H) :
    IsAddSubgroupClosure (H.subtype '' K) ↔ IsAddSubgroupClosure K := sorry

/-- Exercise 6.2.2, forward direction: for a subgroup `K` of `H`, restricting the image
`K.map H.subtype` in the ambient group `G` back along the inclusion recovers `K`. -/
theorem exercise_6_2_2_map {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (K : AddSubgroup H) :
    (K.map H.subtype).addSubgroupOf H = K := sorry

/-- Exercise 6.2.2, reverse direction: an ambient subgroup `K ≤ H` is recovered as a subgroup of
`G` by restricting to `H` with `AddSubgroup.addSubgroupOf` and mapping back along the inclusion. -/
theorem exercise_6_2_2_comap {G : Type u} [AddCommGroup G]
    (H : AddSubgroup G) (K : AddSubgroup G) (hK : K ≤ H) :
    (K.addSubgroupOf H).map H.subtype = K :=
  sorry

/-- Exercise 6.2.2, membership bridge: an element of the carrier of `H` lies in `K` exactly when
its ambient value lies in the image `H.subtype '' K`. -/
theorem exercise_6_2_2_mem {G : Type u} [AddCommGroup G] (H : AddSubgroup G) (K : Set H) (x : H) :
    x ∈ K ↔ (x : G) ∈ H.subtype '' K :=
  sorry

end Ch6

end

/-
Exercise 6.2.2 canonical reuse: the subtype inclusion of `H ≤ G`, its containment and
membership transport lemmas, and the §6.2 set-level closure owner used on both sides of the
equivalence.
-/
#check @AddSubgroup.subtype
#check @AddSubgroup.addSubgroupOf
#check @AddSubgroup.mem_addSubgroupOf
#check @Subgroup.map_subgroupOf_eq_of_le
#check @Ch6.IsAddSubgroupClosure
#check @AddSubgroup.MapSubtype.orderIso
#check @AddSubgroup.MapSubtype.orderIso_apply_coe
