/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units

/-!
# Example 7.2.2: units in `ZMod n` and when `ZMod n` is a field

Let `n` be a positive integer. The units of the residue ring `ZMod n` (the source's `ℤₙ`) are the
residue classes `[a]ₙ` with `gcd(a, n) = 1`. In particular, if `n` is prime every non-zero residue
class is a unit, while if `n` is composite some non-zero residue class is not a unit. Hence
`ZMod n` is a field if and only if `n` is prime.

The source's group of units `ℤₙ^*` is exactly mathlib's `(ZMod n)ˣ`, consistent with the notation of
`§2.5` (`Ch2/Example_2_5_3_Units.lean`); no new owner is introduced for it. Each clause below is a
thin source-facing bridge over shipped `ZMod`/`IsField` API (`ZMod.isUnit_iff_coprime`,
`ZMod.isUnit_prime_iff_not_dvd`, `ZMod.instField`, `Field.toIsField`).
-/

public section

namespace Ch7

/-- Example 7.2.2 (1): a residue class of `ZMod n`, for `n > 0`, is a unit if and only if its
canonical representative is coprime to `n`. This is the source's "the units in `ℤₙ` are the residue
classes `[a]ₙ` with `gcd(a, n) = 1`", stated on a lifted class. -/
theorem example_7_2_2_zmod_isUnit_iff_coprime (n : ℕ) [NeZero n] (α : ZMod n) :
    IsUnit α ↔ α.val.Coprime n :=
  sorry

/-- Example 7.2.2 (2), textbook-literal companion: the residue class `[a]ₙ` of a natural number
`a` is a unit of `ZMod n` if and only if `gcd(a, n) = 1`. This is the representative form of
`example_7_2_2_zmod_isUnit_iff_coprime`, matching the source's `[a]ₙ` phrasing directly. -/
theorem example_7_2_2_zmod_isUnit_iff_coprime_natCast (a n : ℕ) :
    IsUnit (a : ZMod n) ↔ a.Coprime n :=
  sorry

/-- Example 7.2.2 (3): if `n` is prime, every non-zero residue class of `ZMod n` is a unit. -/
theorem example_7_2_2_zmod_prime_nonzero_isUnit (n : ℕ) [NeZero n] (hn : Nat.Prime n)
    (x : ZMod n) (hx : x ≠ 0) :
    IsUnit x :=
  sorry

/-- Example 7.2.2 (4): if `n` is composite (not prime) and positive, some non-zero residue class
of `ZMod n` is not a unit. -/
theorem example_7_2_2_zmod_composite_exists_nonunit (n : ℕ) (hn : ¬ Nat.Prime n)
    (hnpos : 1 < n) :
    ∃ x : ZMod n, x ≠ 0 ∧ ¬ IsUnit x :=
  sorry

/-- Example 7.2.2 (5): `ZMod n` is a field if and only if `n` is prime. This is the source's main
conclusion "`ℤₙ` is a field if and only if `n` is prime", stated through the data-free `IsField`
predicate so that it is transport-friendly. -/
theorem example_7_2_2_zmod_isField_iff_prime (n : ℕ) :
    IsField (ZMod n) ↔ Nat.Prime n :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Example 7.2.2, plus the source-facing bridge lemmas.
#check @ZMod.isUnit_iff_coprime
#check @ZMod.unitOfCoprime
#check @ZMod.coe_unitOfCoprime
#check @ZMod.val_coe_unit_coprime
#check @ZMod.isUnit_prime_iff_not_dvd
#check @ZMod.isUnit_prime_of_not_dvd
#check @ZMod.instField
#check @Field.toIsField
#check @Ch7.example_7_2_2_zmod_isUnit_iff_coprime
#check @Ch7.example_7_2_2_zmod_isUnit_iff_coprime_natCast
#check @Ch7.example_7_2_2_zmod_prime_nonzero_isUnit
#check @Ch7.example_7_2_2_zmod_composite_exists_nonunit
#check @Ch7.example_7_2_2_zmod_isField_iff_prime
