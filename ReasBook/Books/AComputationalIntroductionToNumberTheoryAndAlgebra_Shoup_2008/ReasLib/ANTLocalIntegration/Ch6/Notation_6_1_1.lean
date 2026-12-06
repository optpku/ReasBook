/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Defs

/-!
# Notation 6.1.1: unambiguous finite products and sums

Shoup, Notation 6.1 (§6.1): in an abelian group `G` with operation `⋆`, the expression
`a₁ ⋆ ⋯ ⋆ a_k` for elements `a₁, …, a_k ∈ G` may be written without parentheses, because
associativity makes every explicit parenthesization give the same value, and commutativity makes
the value independent of the order of the `a_i`.

Translation. The chapter works additively, so `G` is mathlib's `AddCommGroup G` and the operation
`⋆` is `+`. A finite family `a₁, …, a_k` is encoded as a list `l : List G`, and the parenthesized
expression is encoded by `l.sum`, the total left-nested fold over the list; being a total fold,
`l.sum` already internalizes associativity, so every parenthesization of the same list yields the
same value. Commutativity is captured by the atomic theorem `notation_6_1_1_sum_eq_of_perm`:
two lists related by a permutation `~` have equal sums. The companion
`notation_6_1_1_multiset_sum_eq` records that the value depends only on the multiset of terms.
-/

public section

universe u

namespace Ch6

/-- Notation 6.1.1: for an abelian group `G` (written additively) and lists `l₁ l₂ : List G` with
`l₁ ~ l₂` (the lists are permutations of one another), the sums `l₁.sum` and `l₂.sum` agree; so
reordering the `a_i` does not change the value of `a₁ ⋆ ⋯ ⋆ a_k`. -/
theorem notation_6_1_1_sum_eq_of_perm {G : Type u} [AddCommGroup G] {l₁ l₂ : List G}
    (h : l₁.Perm l₂) : l₁.sum = l₂.sum :=
  sorry

/-- Notation 6.1.1: if two lists `l₁ l₂ : List G` of elements of an abelian group have the same
multiset of terms, then their sums agree; the value of `a₁ ⋆ ⋯ ⋆ a_k` depends only on the terms
and not on their order. -/
theorem notation_6_1_1_multiset_sum_eq {G : Type u} [AddCommGroup G] {l₁ l₂ : List G}
    (h : (l₁ : Multiset G) = l₂) : l₁.sum = l₂.sum :=
  sorry

/-- Grouping two consecutive blocks preserves the source sum. -/
theorem notation_6_1_1_sum_blocks {G : Type u} [AddCommGroup G] (l₁ l₂ : List G) :
    (l₁ ++ l₂).sum = l₁.sum + l₂.sum :=
  List.sum_append

end Ch6

end

-- Notation 6.1.1 (canonical owners): permutation invariance of finite sums and products in
-- mathlib, and the multiset presentation of an unordered product.
#check @List.Perm.sum_eq
#check @List.Perm.prod_eq
#check @Multiset.prod_coe
