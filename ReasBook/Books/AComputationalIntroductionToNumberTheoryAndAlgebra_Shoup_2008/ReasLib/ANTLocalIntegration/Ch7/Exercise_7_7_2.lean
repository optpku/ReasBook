/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.Data.ZMod.Units
public import Mathlib.RingTheory.ZMod.UnitsCyclic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Exercise 7.7.2: the subgroup of squares of `ℤₙ*` for `n = pq` with `p`, `q` safe primes

Shoup, §7.5 "The structure of `ℤₙ*`", Exercise 7.70 (carried under this item's label
`Exercise 7.7.2`): let `n = pq`, where `p` and `q` are distinct primes with `p = 2p' + 1` and
`q = 2q' + 1`, and where `p'` and `q'` are themselves prime. Show that the subgroup `(ℤₙ*)²` of
squares is a cyclic group of order `p'q'`.

Translation: the source's unit group `ℤₙ*` is mathlib's `(ZMod n)ˣ`, its subgroup of squares
`(ℤₙ*)²` is mathlib's canonical `Subgroup.square (ZMod n)ˣ` (whose membership is the predicate
`IsSquare`), "cyclic group" is the predicate `IsCyclic`, and "order `p'q'`" is the cardinality
`Nat.card`. The exercise introduces no new mathematical object, so the main entries are thin
source-facing bridge theorems over these shipped owners.

The two independent conclusions (cyclicity and order) are stated as the atomic theorems
`exercise_7_7_2_square_units_isCyclic` and `exercise_7_7_2_square_units_card`. Membership in
`(ℤₙ*)²` is the shipped mathlib characterization `Subgroup.mem_square`, so no local membership
bridge is introduced.
-/

public section

namespace Ch7

/-- Exercise 7.7.2 (1): let `p` and `q` be distinct primes with `p = 2p' + 1`, `q = 2q' + 1`, and
`p'`, `q'` prime (so `p`, `q` are safe primes). Then the subgroup of squares
`(ℤₙ*)² = Subgroup.square (ZMod (p*q))ˣ` is cyclic. -/
theorem exercise_7_7_2_square_units_isCyclic (p q p' q' : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp' : p'.Prime) (hq' : q'.Prime) (hp_eq : p = 2 * p' + 1) (hq_eq : q = 2 * q' + 1)
    (hne : p ≠ q) :
    IsCyclic (Subgroup.square (ZMod (p * q))ˣ) :=
  sorry

/-- Exercise 7.7.2 (2): under the same safe-prime hypotheses, the subgroup of squares
`(ℤₙ*)² = Subgroup.square (ZMod (p*q))ˣ` has order `p'q'`. -/
theorem exercise_7_7_2_square_units_card (p q p' q' : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hp' : p'.Prime) (hq' : q'.Prime) (hp_eq : p = 2 * p' + 1) (hq_eq : q = 2 * q' + 1)
    (hne : p ≠ q) :
    Nat.card (Subgroup.square (ZMod (p * q))ˣ) = p' * q' :=
  sorry

end Ch7

end

-- Canonical mathlib owners and source-facing bridges reused by Exercise 7.7.2.
#check @Subgroup.square
#check @Subgroup.mem_square
#check @IsSquare
#check @Ch7.exercise_7_7_2_square_units_isCyclic
#check @Ch7.exercise_7_7_2_square_units_card
