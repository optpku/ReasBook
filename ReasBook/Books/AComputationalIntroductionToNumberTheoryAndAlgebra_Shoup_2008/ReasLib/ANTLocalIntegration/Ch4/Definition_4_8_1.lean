/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_8_1_Positions

/-!
# Definition 4.8.1 (source §4.6.2, "Chinese remaindering with errors"): the good and bad position
sets `G` and `B`

The source (Shoup, §4.6.2) fixes the original, correct encoding `(a 1, …, a k)` of a message `a` and
the corrupted encoding `(b 1, …, b k)` received by Bob over an imperfect network, and defines the
two position subsets

* `G ⊆ {1, …, k}`, the set of "good" positions `i` with `a i = b i`, and
* `B ⊆ {1, …, k}`, the set of "bad" positions `i` with `a i ≠ b i`,

with the standing assumption `|B| ≤ ℓ` for a specified parameter `ℓ`.

## Translation

The reusable owner of this item is `CRTWithErrors.GoodBadPositions`
(`Ch4/Definition_4_8_1_Positions.lean`), the explicit pair of `Finset`s `(G, B)` over an abstract
finite coordinate type `ι` with decidable values. The membership conditions `a i = b i` / `a i ≠ b i`
are recovered by the `ofEncodings` constructor together with the `good_mem_iff` / `bad_mem_iff`
specs. This file keeps the labeled source-facing entry as a thin bridge to that owner. Statements
only; every proof body is `:= sorry`.
-/

public section

namespace CRTWithErrors

universe u v

/-- Definition 4.8.1: the "good" and "bad" position sets `G` and `B` of the source's encodings
`(a i)` and `(b i)`. Given the original, correct encoding `a` and the corrupted encoding `b`, `G`
is the set of "good" positions `i` with `a i = b i` and `B` the set of "bad" positions `i` with
`a i ≠ b i`; the source's standing assumption is `|B| ≤ ℓ`. This is the thin source-facing entry
for the reusable owner `GoodBadPositions`: `goodBadPositions a b` is exactly
`GoodBadPositions.ofEncodings a b`, whose `good` and `bad` fields recover the source's membership
clauses through `goodBadPositions_good_mem_iff` and `goodBadPositions_bad_mem_iff`. -/
def goodBadPositions {ι : Type u} {α : Type v} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (a b : ι → α) : GoodBadPositions ι :=
  GoodBadPositions.ofEncodings a b

/-- Bridge for the `G` clause of Definition 4.8.1: for the pair `goodBadPositions a b` built from
the two encodings, a coordinate is "good" exactly when `a i = b i`, recovering the source's
`G = {i | a i = b i}` verbatim in Lean membership form. -/
theorem goodBadPositions_good_mem_iff {ι : Type u} {α : Type v} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (a b : ι → α) {i : ι} :
    i ∈ (goodBadPositions a b).good ↔ a i = b i :=
  sorry

/-- Bridge for the `B` clause of Definition 4.8.1: for the pair `goodBadPositions a b` built from
the two encodings, a coordinate is "bad" exactly when `a i ≠ b i`, recovering the source's
`B = {i | a i ≠ b i}` verbatim in Lean membership form. -/
theorem goodBadPositions_bad_mem_iff {ι : Type u} {α : Type v} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (a b : ι → α) {i : ι} :
    i ∈ (goodBadPositions a b).bad ↔ a i ≠ b i :=
  sorry

end CRTWithErrors

-- Canonical anchors for this item: the reusable owner of the `(G, B)` pair and its companion API.
#check CRTWithErrors.GoodBadPositions
#check CRTWithErrors.GoodBadPositions.ofEncodings
#check CRTWithErrors.GoodBadPositions.good_mem_iff
#check CRTWithErrors.GoodBadPositions.bad_mem_iff
#check CRTWithErrors.GoodBadPositions.good_union_bad
#check CRTWithErrors.GoodBadPositions.good_disjoint_bad
#check CRTWithErrors.GoodBadPositions.bad_eq_compl_good
#check CRTWithErrors.GoodBadPositions.card_add_card_ofEncodings
#check CRTWithErrors.goodBadPositions
#check CRTWithErrors.goodBadPositions_good_mem_iff
#check CRTWithErrors.goodBadPositions_bad_mem_iff

end
