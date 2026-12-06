/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

/-!
# `GoodBadPositions`: the good/bad position pair of Definition 4.8.1

Shoup §4.6.2 ("Chinese remaindering with errors") fixes the original, correct encoding
`(a i)` of a message and the corrupted encoding `(b i)` received by Bob, both indexed by the
finite coordinate set `{1, …, k}`. Definition 4.8.1 introduces the two position subsets

* `G ⊆ {1, …, k}`, the set of *good* positions `i` with `a i = b i`, and
* `B ⊆ {1, …, k}`, the set of *bad* positions `i` with `a i ≠ b i`,

together with the standing assumption `|B| ≤ ℓ`.

## Translation

* the source's coordinate set `{1, …, k}` is an arbitrary index type `ι` with `[Fintype ι]` and
  `[DecidableEq ι]`, matching the §4.6.2 items `CRTWithErrorsRemark.Setup` and
  `CRTWithErrors.IntCRTSetup`, which already use an abstract `ι`;
* the encodings are arbitrary decidable functions `ι → α` (the source's `a i`, `b i`), so the
  same owner covers the integer CRT case and any residue/evaluation case;
* `G` and `B` are the concrete `Finset`s `GoodBadPositions.good`, `GoodBadPositions.bad` of a
  `GoodBadPositions` value, and the source's membership conditions `a i = b i` / `a i ≠ b i` are
  recovered through the `ofEncodings` constructor and its `good_mem_iff` / `bad_mem_iff` specs.

This is the item-owned foundation module: it owns the primitive `GoodBadPositions` data pair and
its companion API, and is imported directly by `Ch4.Definition_4_8_1` and later §4.6.2 items.
The value carrier `α` is only used by the `ofEncodings` constructor: a `(G, B)` pair is two sets of
positions, so it does not mention the values, and the same owner is therefore usable over dependent
tuple carriers such as `Π i, ZMod (n i)`, where no uniform value type is available.
Statements only; every proof body is `:= sorry`.
-/

public section

namespace CRTWithErrors

universe u v

/-- Definition 4.8.1 (data owner): the pair `(G, B)` of "good" and "bad" position sets of the
source's encodings `(a i)` and `(b i)`. `G` is the set of good positions `i` with `a i = b i` and
`B` the set of bad positions `i` with `a i ≠ b i`; the source's standing assumption is
`|B| ≤ ℓ`. The pair is stored as an explicit `Type`-valued object so later items can name, pass,
and transport it, with the membership characterization supplied by the `ofEncodings` constructor
and the `good_mem_iff` / `bad_mem_iff` companions. -/
structure GoodBadPositions (ι : Type u) [Fintype ι] [DecidableEq ι] where
  /-- The set `G` of "good" positions `i` with `a i = b i`. -/
  good : Finset ι
  /-- The set `B` of "bad" positions `i` with `a i ≠ b i`. -/
  bad : Finset ι

namespace GoodBadPositions

/-- Companion constructor: build the `(G, B)` pair from the source's two encodings `a` and `b`,
with `good := {i | a i = b i}` and `bad := {i | a i ≠ b i}` over the whole coordinate set. This is
the source-faithful entry point; a bare record `mk` from caller-supplied finsets is provided by the
structure's auto-generated constructor when needed. -/
def ofEncodings {ι : Type u} {α : Type v} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (a b : ι → α) : GoodBadPositions ι :=
  { good := Finset.univ.filter (fun i ↦ a i = b i)
    bad := Finset.univ.filter (fun i ↦ a i ≠ b i) }

/-- Membership spec for the good set built by `ofEncodings`: a position is "good" exactly when the
two encodings agree there, recovering the source's `G = {i | a i = b i}`. This and `bad_mem_iff`
together expose the two defining clauses of Definition 4.8.1. -/
theorem good_mem_iff {ι : Type u} {α : Type v} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (a b : ι → α) {i : ι} : i ∈ (ofEncodings a b).good ↔ a i = b i :=
  sorry

/-- Membership spec for the bad set built by `ofEncodings`: a position is "bad" exactly when the
two encodings disagree there, recovering the source's `B = {i | a i ≠ b i}`. -/
theorem bad_mem_iff {ι : Type u} {α : Type v} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (a b : ι → α) {i : ι} : i ∈ (ofEncodings a b).bad ↔ a i ≠ b i :=
  sorry

/-- Partition companion: the good and bad sets cover the whole coordinate set, `G ∪ B = {1, …, k}`,
matching the source's implicit statement that every position is either good or bad. -/
theorem good_union_bad {ι : Type u} {α : Type v} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (a b : ι → α) :
    (ofEncodings a b).good ∪ (ofEncodings a b).bad = Finset.univ :=
  sorry

/-- Partition companion: the good and bad sets are disjoint, so `G` and `B` form a partition of the
coordinate set together with `good_union_bad`. -/
theorem good_disjoint_bad {ι : Type u} {α : Type v} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (a b : ι → α) :
    Disjoint (ofEncodings a b).good (ofEncodings a b).bad :=
  sorry

/-- Bridge: the bad set is the relative complement of the good set in the coordinate set,
`B = {1, …, k} \ G`. This lets later §4.6.2 items flip between the `G`-view (product over the good
positions) and the `B`-view (error locus) of the same data. -/
theorem bad_eq_compl_good {ι : Type u} {α : Type v} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (a b : ι → α) :
    (ofEncodings a b).bad = Finset.univ \ (ofEncodings a b).good :=
  sorry

/-- Cardinality bridge: for any `(G, B)` pair built from the source's encodings, the good and bad
counts sum to the number of coordinates, `|G| + |B| = k`. Combined with `bad_eq_compl_good`, this
exposes the quantity `|B|` of the source's standing assumption `|B| ≤ ℓ` through the `Finset.card`
surface used by the §4.6.2 algorithm items. -/
theorem card_add_card_ofEncodings {ι : Type u} {α : Type v} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (a b : ι → α) :
    (ofEncodings a b).good.card + (ofEncodings a b).bad.card = Fintype.card ι :=
  sorry

end GoodBadPositions

end CRTWithErrors

end
