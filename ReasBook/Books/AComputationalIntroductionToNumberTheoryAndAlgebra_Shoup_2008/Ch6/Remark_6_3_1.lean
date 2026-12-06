/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Remark_6_3_1_Quotient

/-!
# Remark 6.3.1: the congruence modulo `H` is an equivalence relation, with cosets as classes

Shoup, section 6.3, Remark 6.3.1: analogous to Theorem 2.2, with the subgroup `H` fixed, the binary
relation `· ≡ · (mod H)` is an equivalence relation on the set `G`. Consequently `G` is partitioned
by the classes `[a]_H`, and each class is the coset `a + H = {a + h : h ∈ H}`.

Translation. The congruence `a ≡ b (mod H)`, meaning `a - b ∈ H`, is the project predicate
`Ch6.AddCongruentMod`, and its equivalence-relation packaging is already the setoid
`Ch6.instSetoidAddCongruentMod H` from Theorem 6.3.1; the classes are the quotient elements
`Quotient (instSetoidAddCongruentMod H)`. The equality criterion for classes, the coset
description `[a]_H = a + H` and the partition of `G` into cosets are the established bridges
`mem_sameClass_iff`, `mem_leftAddCoset_iff`, `class_subset_eq_addCoset`,
`classes_instSetoidAddCongruentMod` and `isPartition_classes_instSetoidAddCongruentMod`. The remark
thus only identifies existing owners, so its labeled entry is a `#check` block.
-/

/-! Remark 6.3.1: with `H : AddSubgroup G` fixed in an abelian group `G`, the relation
`a ≡ b (mod H)`, meaning `a - b ∈ H` (`Ch6.AddCongruentMod H a b`), is an equivalence relation on
`G`, owned by the setoid `Ch6.instSetoidAddCongruentMod H`; its classes are the cosets
`[a]_H = a + H`. -/

#check @Ch6.AddCongruentMod
#check @Ch6.addCongruentMod_iff
#check @Ch6.addCongruentMod_eq_add_iff
#check @Ch6.instSetoidAddCongruentMod
#check @Ch6.instSetoidAddCongruentMod_rel_iff
#check @Ch6.mem_sameClass_iff
#check @Ch6.mem_leftAddCoset_iff
#check @Ch6.class_subset_eq_addCoset
#check @Ch6.classes_instSetoidAddCongruentMod
#check @Ch6.isPartition_classes_instSetoidAddCongruentMod
