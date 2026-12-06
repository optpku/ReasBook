/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.IndexNormal

/-!
# Exercise 6.3.4: sums of two non-members of an index-two subgroup

Shoup, Exercise 6.18 (labelled Exercise 6.3.4 here), §6.3 *Cosets and quotient groups*. Let `G` be
an abelian group, written additively, and let `H ≤ G` be a subgroup with index `[G : H] = 2`. If
`a, b ∈ G \ H`, then `a + b ∈ H`.

The source's index `[G : H]` is the bundled field `H.index` of mathlib's `AddSubgroup G`, and the
set difference `G \ H` is rendered as the hypotheses `a ∉ H` and `b ∉ H`. The canonical engine is
mathlib's `AddSubgroup.add_mem_iff_of_index_two`, which reduces membership of `a + b` to the
equivalence `a ∈ H ↔ b ∈ H`; the source fact is its corollary under two non-membership hypotheses.
The main labeled entry is the source's implication and the `_iff` companion exposes the canonical
characterization, with a normality companion tying the index-two hypothesis to the section's normal
subgroup material.
-/

public section

universe u

namespace Ch6

/-- Exercise 6.3.4: if `G` is an abelian additive group, `H : AddSubgroup G` has index two and
`a, b ∉ H`, then `a + b ∈ H`. This is the additive form of Shoup's Exercise 6.18, and follows from
`AddSubgroup.add_mem_iff_of_index_two`, since `a ∉ H` and `b ∉ H` make `a ∈ H ↔ b ∈ H` true. -/
theorem exercise_6_3_4 {G : Type u} [AddCommGroup G] (H : AddSubgroup G) {a b : G}
    (h : H.index = 2) (ha : a ∉ H) (hb : b ∉ H) : a + b ∈ H :=
  sorry

/-- Companion characterisation for `exercise_6_3_4`: in an additive group `G` and an index-two
subgroup `H`, the sum `a + b` lies in `H` exactly when `a` and `b` agree on membership in `H`.
This is mathlib's `AddSubgroup.add_mem_iff_of_index_two`, surfaced for the section's additive
vocabulary so later proofs can close membership goals by parity of the two memberships. -/
theorem exercise_6_3_4_iff {G : Type u} [AddCommGroup G] (H : AddSubgroup G) {a b : G}
    (h : H.index = 2) : a + b ∈ H ↔ (a ∈ H ↔ b ∈ H) :=
  sorry

/-- Companion for `exercise_6_3_4`: an index-two additive subgroup is normal. This records the
normality underlying the coset-parity argument used in the section; mathlib owns the multiplicative
version `Subgroup.normal_of_index_eq_two` but exposes no additive image of it. -/
theorem exercise_6_3_4_index {G : Type u} [AddCommGroup G] (H : AddSubgroup G)
    (h : H.index = 2) : H.Normal :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Exercise 6.3.4: the index-two membership law, the index-two
-- characterisations, the multiplicative index-two normality consequence, and the item-owned
-- owner/companions and labeled source-facing entry.
#check @AddSubgroup.add_mem_iff_of_index_two
#check @AddSubgroup.index_eq_two_iff_exists_notMem_and
#check @AddSubgroup.index_eq_two_iff
#check @Subgroup.normal_of_index_eq_two
#check @Ch6.exercise_6_3_4
#check @Ch6.exercise_6_3_4_iff
#check @Ch6.exercise_6_3_4_index
