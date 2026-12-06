/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Definition_1_2_1

/-!
# Exercise 1.2.1: add-closed subsets of `ℤ` are ideals iff they are closed under negation

The source asks: let `I` be a non-empty set of integers closed under addition, i.e. `a + b ∈ I`
for all `a, b ∈ I`. Show that `I` is an ideal (Definition 1.2.1) if and only if `-a ∈ I` for all
`a ∈ I`.

The forward direction uses the multiplication clause of Definition 1.2.1 at `z = -1`: every ideal
is closed under negation. For the converse, an additively closed set closed under negation is an
additive subgroup of `ℤ` (it is an `AddSubgroup` via `AddSubgroup.closure`), hence in particular
non-empty and closed under multiplication by every integer, so it satisfies the three clauses of
`Int.IsIdeal`. The canonical owner of "closed under addition" is mathlib's
`AddSubgroup.closure`-API; the predicate "is an ideal of `ℤ`" is the repository owner
`Int.IsIdeal` from Definition 1.2.1, which is reused unchanged here.
-/

public section

open Set

namespace Int

/-- Exercise 1.2.1: let `I` be a set of integers that is non-empty and closed under addition,
i.e. `a + b ∈ I` for all `a, b ∈ I`. Then `I` is an ideal of `ℤ` in the sense of Definition 1.2.1
exactly when `I` is closed under negation, `-a ∈ I` for all `a ∈ I`. -/
theorem isIdeal_iff_neg_mem_of_addClosed (I : Set ℤ)
    (hc : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) (hne : I.Nonempty) :
    IsIdeal I ↔ ∀ a ∈ I, -a ∈ I :=
  sorry

/-- The forward direction of Exercise 1.2.1: an ideal `I` of `ℤ` that is already known to be
closed under addition is closed under negation, using the multiplication clause of Definition
1.2.1 at `z = -1`. -/
theorem neg_mem_of_isIdeal_of_addClosed (I : Set ℤ)
    (hc : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) (hI : IsIdeal I) : ∀ a ∈ I, -a ∈ I :=
  sorry

/-- The converse direction of Exercise 1.2.1: a non-empty set `I` of integers that is closed under
addition and under negation is an ideal of `ℤ` in the sense of Definition 1.2.1. -/
theorem isIdeal_of_addClosed_of_negClosed (I : Set ℤ)
    (hc : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) (hne : I.Nonempty) (hn : ∀ a ∈ I, -a ∈ I) :
    IsIdeal I :=
  sorry

/-- Source-facing bridge to the canonical bundled owner: a non-empty set `I` of integers closed
under addition and under negation is the underlying set of some ideal `J : Ideal ℤ`. -/
theorem exists_ideal_eq_of_addClosed_of_negClosed (I : Set ℤ)
    (hc : ∀ a ∈ I, ∀ b ∈ I, a + b ∈ I) (hne : I.Nonempty) (hn : ∀ a ∈ I, -a ∈ I) :
    ∃ J : Ideal ℤ, (J : Set ℤ) = I :=
  sorry

end Int
