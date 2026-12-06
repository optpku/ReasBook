/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_1_3_Shift

/-!
# Exercise 6.1.3: the `g`-shifted abelian group

Shoup, Exercise 6.1.3: let `G` be an abelian group written additively and let `g ∈ G` be an
arbitrary fixed element. Define a new binary operation `⊙` on `G` by `a ⊙ b := a + b + g`.
Then the underlying set `G` under `⊙` again forms an abelian group.

The reusable construction — the translation equivalence `Ch6.shiftEquiv`, the transported abelian
structure `Ch6.shiftedAddCommGroup`, and the companion lemmas `shifted_add_apply` (the displayed
operation `a ⊙ b = a + b + g`), `shifted_add_comm` (its commutativity), `shifted_zero` (the
identity `-g`), and `shifted_neg` (the inverse `-(a + g + g)`) — lives in the directly importable
sibling module `Ch6.Exercise_6_1_3_Shift`. This file keeps the labeled source-facing entry as a
thin bridge to that construction, together with a `#check` block recording the canonical mathlib
owners being reused.

The shifted structure depends on the chosen `g`, so it is not a global inferable instance. The
labeled entry below therefore refers to the shifted operation, zero, and negation through the
*explicit* structure value `Ch6.shiftedAddCommGroup g` (written `@Add.add G
(Ch6.shiftedAddCommGroup g).toAdd`, and likewise for `0` and `-`), rather than switching the
ambient instance.
-/

@[expose] public section

universe u

namespace Ch6

/-- Exercise 6.1.3 (1): for an abelian group `G` (additive notation) and a fixed element `g ∈ G`,
the underlying set `G` under the operation `a ⊙ b := a + b + g` forms a group: the transported
structure `Ch6.shiftedAddCommGroup g` carries that very operation, so its addition is the source's
`⊙`. -/
theorem shifted_isAbelianGroup {G : Type u} [AddCommGroup G] (g : G) :
    (∀ a b : G, @Add.add G (shiftedAddCommGroup g).toAdd a b = a + b + g) ∧
      (∀ a b : G, @Add.add G (shiftedAddCommGroup g).toAdd a b =
        @Add.add G (shiftedAddCommGroup g).toAdd b a) :=
  sorry

/-- Exercise 6.1.3 (2): the group `G` under the operation `a ⊙ b := a + b + g` is *abelian*, i.e.
the shifted addition is commutative. -/
theorem shifted_isAbelianGroup_comm {G : Type u} [AddCommGroup G] (g : G) :
    ∀ a b : G, @Add.add G (shiftedAddCommGroup g).toAdd a b =
      @Add.add G (shiftedAddCommGroup g).toAdd b a :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by Exercise 6.1.3, and the shipped source-facing entry:
#check @Equiv.addRight
#check @Equiv.addRight_symm
#check @Equiv.addCommGroup
#check @Ch6.shiftEquiv
#check @Ch6.shiftedAddCommGroup
#check @Ch6.shifted_isAbelianGroup
#check @Ch6.shifted_isAbelianGroup_comm
