/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GroupWithZero.Associated
public import Mathlib.Data.ZMod.Basic

/-!
# Exercise 7.2.5 (source Exercise 7.7): mutual divisibility in `ZMod n` gives a unit multiple

Shoup, §7.1.2, Exercise 7.7 (carried under this item's label `Exercise 7.2.5`):

> Show that for all `n ≥ 1`, and for all `a, b ∈ ℤₙ`, if `a ∣ b` and `b ∣ a`, then `ar = b` for
> some `r ∈ ℤₙ*`.

Translation: `ℤₙ` is `ZMod n`, `ℤₙ*` is the unit group `(ZMod n)ˣ`, and `a ∣ b` is the ring
divisibility (`Dvd`) of the `CommRing (ZMod n)` instance, i.e. `∃ r, a * r = b`. The hint's point
that `a` and `b` may be zero divisors is reflected in the absence of any non-zero-divisor
hypothesis, in contrast with Theorem 7.2.2 (source Theorem 7.4(i)).

The mathematical owner is mathlib's `Associated` on the commutative monoid `ZMod n`:
`Associated a b` is exactly `∃ r : (ZMod n)ˣ, a * r = b`. Mathlib's `associated_of_dvd_dvd`
requires `IsLeftCancelMulZero`, which fails for `ZMod n` when `n` is composite (e.g.
`2 * 0 = 2 * 2` in `ZMod 4`), so mutual divisibility must be handled directly rather than
through the cancellation-based lemma. The main labeled entry is the source-facing unit-witness
form.
-/

public section

namespace Ch7

/-- Exercise 7.2.5: for `n ≥ 1` and `a b : ZMod n`, if `a ∣ b` and `b ∣ a`, then `a * r = b` for
some unit `r ∈ (ZMod n)ˣ` with `ZMod n` as a commutative ring and no non-zero-divisor hypothesis.
The hypothesis `n ≥ 1` is part of the source setup. -/
theorem exercise_7_2_5_dvd_dvd_imp_exists_unit_mul (n : ℕ) (hn : 1 ≤ n) (a b : ZMod n)
    (hab : a ∣ b) (hba : b ∣ a) : ∃ r : (ZMod n)ˣ, a * (r : ZMod n) = b :=
  sorry

/-- Canonical-owner companion to the unit-witness form: on `ZMod n`, mutual divisibility yields
`Associated a b`, i.e. `a` is a unit multiple of `b`. No cancellation hypothesis is imposed, so
zero divisors are allowed. -/
theorem exercise_7_2_5_associated (n : ℕ) (hn : 1 ≤ n) (a b : ZMod n)
    (hab : a ∣ b) (hba : b ∣ a) : Associated a b :=
  sorry

end Ch7

end
