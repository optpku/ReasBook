/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_2_1_Closure
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Definition_6_2_1

/-!
# Theorem 6.2.1: subgroups of an abelian group are abelian groups

Shoup, Theorem 6.6 (labelled Theorem 6.2.1 here), §6.2. If `G` is an abelian group and `H` is a
subgroup of `G`, then `H` contains `0_G`; moreover, the operation of `G` restricted to `H` makes `H`
into an abelian group whose identity is `0_G`.

Translation. The chapter works additively, so the subgroup is the bundled `H : AddSubgroup G` and
the restricted operation is the addition of the ambient group acting on `H`. The first clause is
membership of `0_G` in `H`. The second clause is cut into the data it needs, namely closure under
addition and closure under negation; the inherited abelian-group structure on `H` is mathlib's
canonical instance `AddSubgroup.toAddCommGroup`, whose identity is definitionally `0_G`, and is
recorded by the canonical-owner block rather than re-exposed as a new term. The set-level
"`H` is a subgroup of `G`" wording of Definition 6.2.1 is
recovered by the bridge `theorem_6_2_1_set_zero_mem`.
-/

@[expose] public section

universe u

namespace Ch6

/-- Theorem 6.2.1 (1): if `G` is an abelian group and `H` is a subgroup of `G`, then `H` contains
the identity `0_G`. -/
theorem theorem_6_2_1_zero_mem {G : Type u} [AddCommGroup G] (H : AddSubgroup G) : (0 : G) ∈ H :=
  H.zero_mem

/-- Theorem 6.2.1 (2): the addition of an abelian group `G`, restricted to a subgroup `H`, is
closed: if `a, b ∈ H` then `a + b ∈ H`, so it restricts to a binary operation on `H`. -/
theorem theorem_6_2_1_add_mem {G : Type u} [AddCommGroup G] (H : AddSubgroup G) :
    ∀ a b : G, a ∈ H → b ∈ H → a + b ∈ H :=
  fun _ _ ha hb ↦ H.add_mem ha hb

/-- Theorem 6.2.1 (3): the restricted operation on a subgroup `H` has inverses in `H`: if
`a ∈ H` then `-a ∈ H`, where `-a` is the inverse of `a` in `G`. -/
theorem theorem_6_2_1_neg_mem {G : Type u} [AddCommGroup G] (H : AddSubgroup G) :
    ∀ a : G, a ∈ H → -a ∈ H :=
  fun _ ha ↦ H.neg_mem ha

/-- Theorem 6.2.1 (4): set-level bridge through Definition 6.2.1. If `S : Set G` is a subgroup of
the abelian group `G` in the sense of `Ch6.IsAddSubgroupClosure`, then `S` contains `0_G`. -/
theorem theorem_6_2_1_set_zero_mem {G : Type u} [AddCommGroup G] {S : Set G}
    (h : IsAddSubgroupClosure S) : (0 : G) ∈ S :=
  by
    change ∃ K : AddSubgroup G, (K : Set G) = S at h
    rcases h with ⟨K, rfl⟩
    exact K.zero_mem

end Ch6

end

/-! Canonical mathlib owners reused by Theorem 6.2.1. -/

-- The subgroup carrier inherits the abelian-group structure from the ambient group
#check @AddSubgroup.toAddCommGroup
#check @Subgroup.toCommGroup
-- The identity of the inherited structure is the ambient identity
#check @AddSubgroup.zero_mem
#check @Subgroup.one_mem
-- The restricted operation and its inverses stay in the subgroup
#check @AddSubgroup.add_mem
#check @AddSubgroup.neg_mem
#check @Subgroup.mul_mem
#check @Subgroup.inv_mem
-- The set-level reading of "`S` is a subgroup of `G`" from Definition 6.2.1
#check @Ch6.IsAddSubgroupClosure
#check @Ch6.addSubgroupOfClosure
