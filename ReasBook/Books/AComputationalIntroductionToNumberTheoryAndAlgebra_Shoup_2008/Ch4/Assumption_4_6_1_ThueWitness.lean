/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

/-!
# Assumption 4.6.1 foundation: the hidden (4.7) pair

The source passage (Shoup, §4.6, printed p.90, immediately after Theorem 4.6.1 / source
Theorem 4.8) fixes `n, b, r*, t* ∈ ℤ` "as in the above theorem" and posits integers `r, t` with
`r ≡ b * t (mod n)`, `|r| ≤ r*`, `0 < |t| ≤ t*` (condition (4.7)), whose values are not given.

This module owns the reusable data bundle for that pair, `ThueCongruenceWitness`, together with
the pointwise predicate `IsThueCongruence` describing (4.7) literally in terms of the raw
integers, so that later files can import the bundle directly instead of the full source-facing
item. The standing hypotheses `0 ≤ r*`, `0 < t*`, `n > 2 * r* * t*` are *not* stored in the
bundle: they are hypotheses of Theorem 4.6.1 and Theorem 4.6.2 and are carried explicitly by the
bridge theorems that need them.

The numerator bound is the source's `|r| ≤ r*`, rendered as `r.natAbs ≤ rStar` (the form used
throughout `Ch4`); it is *not* `r.natAbs ≤ rStar.natAbs`. The integers `rStar`, `tStar` are
integers, while `natAbs` produces a natural number, so `rStar.natAbs = rStar` under the standing
sign hypotheses.
-/

public section

namespace RationalReconstruction

/-- The pointwise form of condition (4.7) of Theorem 4.6.1: `r ≡ b * t (mod n)`, `|r| ≤ r*`,
and `0 < |t| ≤ t*`. This names the raw-integer content of the assumption so that it can be stated
without constructing a bundle. The standing hypotheses of Theorem 4.6.1 (`0 ≤ r*`, `0 < t*`,
`n > 2 * r* * t*`) are not part of (4.7) and are carried explicitly by the bridge theorems that
need them. -/
abbrev IsThueCongruence (n b rStar tStar r t : ℤ) : Prop :=
  Int.ModEq n (b * t) r ∧ r.natAbs ≤ rStar ∧ 0 < t.natAbs ∧ t.natAbs ≤ tStar.natAbs

/-- The bundle of the hidden (4.7) pair: integers `r`, `t` together with the condition that they
satisfy (4.7) of Theorem 4.6.1. The data fields are plain integers; only the `Prop` field is
deferred. -/
structure ThueCongruenceWitness (n b rStar tStar : ℤ) where
  /-- The numerator `r ∈ ℤ` of the (4.7) pair. -/
  r : ℤ
  /-- The denominator `t ∈ ℤ` of the (4.7) pair. -/
  t : ℤ
  /-- The pair satisfies (4.7): `r ≡ b * t (mod n)`, `|r| ≤ r*`, `0 < |t| ≤ t*`. -/
  satisfiesThue : IsThueCongruence n b rStar tStar r t

/-- Pointwise characterization of `IsThueCongruence` (condition (4.7)): the congruence
`r ≡ b * t (mod n)`, the numerator bound `|r| ≤ r*`, and the denominator bounds
`0 < |t| ≤ t*`. -/
theorem satisfiesThue_iff {n b rStar tStar r t : ℤ} :
    IsThueCongruence n b rStar tStar r t ↔
      (Int.ModEq n (b * t) r ∧ r.natAbs ≤ rStar ∧ 0 < t.natAbs ∧
        t.natAbs ≤ tStar.natAbs) :=
  sorry

/-- The congruence half of (4.7): `w.r ≡ b * w.t (mod n)`. -/
theorem ThueCongruenceWitness.congruence {n b rStar tStar : ℤ}
    (w : ThueCongruenceWitness n b rStar tStar) :
    Int.ModEq n (b * w.t) w.r :=
  sorry

/-- The rectangle half of (4.7): `|w.r| ≤ r*`. -/
theorem ThueCongruenceWitness.numerator_bounds {n b rStar tStar : ℤ}
    (w : ThueCongruenceWitness n b rStar tStar) :
    w.r.natAbs ≤ rStar :=
  sorry

/-- The denominator half of (4.7): `0 < |w.t| ≤ t*`. -/
theorem ThueCongruenceWitness.denominator_bounds {n b rStar tStar : ℤ}
    (w : ThueCongruenceWitness n b rStar tStar) :
    0 < w.t.natAbs ∧ w.t.natAbs ≤ tStar.natAbs :=
  sorry

/-- Constructor of the witness bundle from explicit integers and a proof of (4.7). The data side
(`r`, `t`) is concrete; only the `Prop` field is deferred. -/
def ThueCongruenceWitness.ofPair (n b rStar tStar r t : ℤ)
    (h : IsThueCongruence n b rStar tStar r t) :
    ThueCongruenceWitness n b rStar tStar where
  r := r
  t := t
  satisfiesThue := h

end RationalReconstruction

end
