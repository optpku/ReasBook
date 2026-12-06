/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_7_1

/-!
# Notation 3.7.1: a note on the notation `len` as opposed to `log`

The source records a convention, not a new mathematical object: when the running time of an
algorithm is expressed in terms of an input `a`, the book writes `len (a)` rather than `log a`.
The stated reasons are (i) esthetic — `len (a)` stresses that the running time is a function of the
bit length of `a` — and (ii) technical — for big-O estimates over an arbitrary domain the relevant
inequalities must hold throughout the domain, so a function such as `log`, which vanishes or is
undefined on some inputs, is inconvenient.

This item introduces no new declaration: the only mathematical content behind the notation is the
length function `len` already owned by §3.3.5, namely `Int.bitLength` (reused here from
`Ch3.Remark_3_7_9_Representation`, re-exported by `Ch3.Definition_3_7_1`, importing the data
foundation `max 1 a.natAbs.size` and its total, nonvanishing character `1 ≤ bitLength a`), which
is the `log`-free, everywhere-defined quantity the notation names. The English rationale above is
the source's motivation for a writing convention and is deliberately not encoded as a Lean
property.
-/

/-
Notation 3.7.1: the source's `len (a)` is the existing section owner `Int.bitLength`, whose value
is `max 1 a.natAbs.size` and which is total and at least `1` (unlike `log`). No new declaration is
introduced because the item is a notation convention; the canonical owners are checked below.
-/
public section

namespace Int

/- Notation 3.7.1: canonical anchors for the notation `len`, i.e. the existing total length
owner `Int.bitLength`, its `ℓ`-bit reading, its defining value away from zero, and its
nonvanishing character. (No declaration, so no declaration docstring.) -/
#check Int.bitLength
#check Int.IsBitLength
#check Int.isBitLength_iff
#check Int.bitLength_eq_size_of_ne_zero'
#check Int.one_le_bitLength
#check Int.natAbs
#check Nat.size
#check Nat.size_pos

end Int

end
