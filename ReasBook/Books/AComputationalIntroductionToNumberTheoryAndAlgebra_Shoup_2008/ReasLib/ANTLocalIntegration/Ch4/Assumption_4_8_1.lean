/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Definition_4_8_1

/-!
# Assumption 4.8.1 (source §4.6.2, "Chinese remaindering with errors"): the bad-position bound
`|B| ≤ ℓ`

Shoup §4.6.2 fixes a specified parameter `ℓ` (the error bound) and imposes the standing assumption

> We shall assume that `|B| ≤ ℓ`, where `ℓ` is some specified parameter,

on the two position sets `G` and `B` supplied by Definition 4.8.1.

## Translation

The source introduces no new carrier, operation, or algebraic structure: this item only constrains
the cardinality of the already-owned bad-position set `B`. The faithful formal object is therefore a
`Prop`-valued predicate on the existing bundled owner
`CRTWithErrors.GoodBadPositions` (`Ch4/Definition_4_8_1_Positions.lean`), reading the source's
`|B|` as `s.bad.card` and keeping the specified parameter `ℓ` as an explicit `ℕ`. The companion
`IsWithinBadBound_iff` exposes the source inequality verbatim, and
`ofEncodings_isWithinBadBound_iff` specializes it to the Definition 4.8.1 encodings `(a i)`,
`(b i)`. Statements only; every proof body is `:= sorry`.
-/

public section

namespace CRTWithErrors

universe u v

namespace GoodBadPositions

/-- Assumption 4.8.1 (source §4.6.2): the bad-position set `B` of `s` has size at most the
specified parameter `ℓ`, that is `|B| ≤ ℓ`. The bound is read through the owner's bad set as
`s.bad.card ≤ ℓ`; `ℓ` is an explicit parameter because it is a specified, noncanonical choice. -/
def IsWithinBadBound {ι : Type u} [Fintype ι] [DecidableEq ι]
    (s : GoodBadPositions ι) (ℓ : ℕ) : Prop :=
  s.bad.card ≤ ℓ

/-- Companion spec for Assumption 4.8.1: the predicate `IsWithinBadBound ℓ` unfolds to the source's
verbatim inequality `|B| ≤ ℓ`, expressed as the cardinality comparison `s.bad.card ≤ ℓ`. -/
theorem IsWithinBadBound_iff {ι : Type u} [Fintype ι] [DecidableEq ι]
    (s : GoodBadPositions ι) (ℓ : ℕ) :
    s.IsWithinBadBound ℓ ↔ s.bad.card ≤ ℓ :=
  sorry

/-- Bridge from Assumption 4.8.1 to Definition 4.8.1: for the pair of positions built from the two
encodings `a` and `b`, the assumption holds exactly when the bad positions `B = {i | a i ≠ b i}`
number at most `ℓ`, reading the source's `|B| ≤ ℓ` at the level of the source encodings. -/
theorem ofEncodings_isWithinBadBound_iff {ι : Type u} {α : Type v} [Fintype ι] [DecidableEq ι]
    [DecidableEq α] (a b : ι → α) (ℓ : ℕ) :
    (ofEncodings a b).IsWithinBadBound ℓ ↔ (ofEncodings a b).bad.card ≤ ℓ :=
  sorry

end GoodBadPositions

end CRTWithErrors

-- Canonical anchors for Assumption 4.8.1: the reused Definition 4.8.1 owner and the new predicate.
#check CRTWithErrors.GoodBadPositions
#check CRTWithErrors.GoodBadPositions.ofEncodings
#check CRTWithErrors.GoodBadPositions.bad_mem_iff
#check CRTWithErrors.GoodBadPositions.card_add_card_ofEncodings
#check CRTWithErrors.GoodBadPositions.IsWithinBadBound
#check @Finset.card
#check @Finset.card_le_card

end
