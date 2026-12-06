/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

public section

/-!
# Notation 2.2.1: `mod` in a congruence versus the `mod` operation

Notation 2.2.1: this usage of the "mod" notation as part of a congruence is not to be
confused with the "mod" operation introduced in §1.1.

The two notions are different objects. The congruence is the predicate `Int.ModEq n a b`
(`a ≡ b [ZMOD n]`), a `Prop` that holds when `n ∣ b - a` (`Int.modEq_iff_dvd`); it is not a
function returning a remainder. The §1.1 operation is the Euclidean remainder
`Int.emod a n` (`a % n`), which returns an element of `ℤ`. A congruence relates two integers
through divisibility; the remainder operation computes a value. Both mathlib objects are checked
below, so the congruence notation and the remainder operation are kept clearly distinct.
-/

/- Notation 2.2.1: the congruence predicate `Int.ModEq n a b` (notation `a ≡ b [ZMOD n]`) is
divisibility of `b - a` (`Int.modEq_iff_dvd`), whereas `Int.emod a n` (notation `a % n`) is the
remainder operation of §1.1 returning `ℤ`. The `mod` inside a congruence is not the `mod`
operation. -/
#check Int.ModEq
#check Int.modEq_iff_dvd
#check Int.emod
