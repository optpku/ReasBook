/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Digits.Lemmas

/-!
# Unsigned base-`B` digit-vector outputs

Reusable foundation for `Ch3/Exercise_3_4_1.lean` (source Exercise 3.4.1, §3.3 Basic integer
arithmetic). The five arithmetic routines announced there return little-endian base-`B` digit
vectors whose digits are less than `B` and whose value is the arithmetic result. In the source,
outputs may carry leading zero digits, so this owner stores the digits and value rather than
forcing the canonical normal form `Nat.digits B value`.
-/

public section

namespace Ch3

/-- Exercise 3.4.1, the unsigned base-`B` digit-vector output: a finite little-endian digit vector
`digits` over `B`, each digit less than `B`, together with the integer `value` it represents, i.e.
`Nat.ofDigits B digits = value`. Leading zero digits are permitted. -/
structure UnsignedBaseBRepresentation (B : ℕ) where
  /-- The little-endian base-`B` digits of the represented value. -/
  digits : List ℕ
  /-- The unsigned integer represented by `digits` in base `B`. -/
  value : ℕ
  /-- Every stored digit is a base-`B` digit. -/
  digits_lt_base : ∀ d ∈ digits, d < B
  /-- The stored value is the digit vector read back in base `B`. -/
  value_eq : Nat.ofDigits B digits = value

/-- Exercise 3.4.1, constructing the unsigned base-`B` representation with exactly the supplied
digits `ds` and value `Nat.ofDigits B ds`, requiring every digit to be less than `B`. -/
def UnsignedBaseBRepresentation.ofDigits (B : ℕ) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < B) : UnsignedBaseBRepresentation B where
  digits := ds
  value := Nat.ofDigits B ds
  digits_lt_base := hds
  value_eq := rfl

/-- Exercise 3.4.1, the normalized digit vector of an unsigned base-`B` representation: the
canonical base-`B` digits `Nat.digits B (Nat.ofDigits B ds)` of the represented value, with leading
zero digits stripped. -/
def UnsignedBaseBRepresentation.canonical (B : ℕ) (hB : 1 < B) (ds : List ℕ)
    (_hds : ∀ d ∈ ds, d < B) : UnsignedBaseBRepresentation B where
  digits := Nat.digits B (Nat.ofDigits B ds)
  value := Nat.ofDigits B ds
  digits_lt_base := fun _ hd ↦ Nat.digits_lt_base hB hd
  value_eq := Nat.ofDigits_digits B (Nat.ofDigits B ds)

/-- The defining equation of the concrete constructor `ofDigits`: its digits are the supplied
vector `ds`. -/
theorem UnsignedBaseBRepresentation.digits_ofDigits (B : ℕ) (hB : 1 < B) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < B) :
    (UnsignedBaseBRepresentation.ofDigits B ds hds).digits = ds :=
  sorry

/-- The defining equation of the concrete constructor `ofDigits`: its value is
`Nat.ofDigits B ds`. -/
theorem UnsignedBaseBRepresentation.value_ofDigits (B : ℕ) (hB : 1 < B) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < B) :
    (UnsignedBaseBRepresentation.ofDigits B ds hds).value = Nat.ofDigits B ds :=
  sorry

/-- The defining equation of the normalized constructor `canonical`: its digits are the canonical
base-`B` digit vector `Nat.digits B (Nat.ofDigits B ds)`. -/
theorem UnsignedBaseBRepresentation.canonical_digits (B : ℕ) (hB : 1 < B) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < B) :
    (UnsignedBaseBRepresentation.canonical B hB ds hds).digits =
      Nat.digits B (Nat.ofDigits B ds) :=
  sorry

/-- Membership characterization of the concrete constructor: a digit vector `d` with digits less
than `B` and a value `v` belong to the constructor output exactly when `d = ds` and
`v = Nat.ofDigits B ds`. -/
theorem UnsignedBaseBRepresentation.mem_ofDigits (B : ℕ) (hB : 1 < B) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < B) :
    (UnsignedBaseBRepresentation.ofDigits B ds hds).digits = ds ∧
      (UnsignedBaseBRepresentation.ofDigits B ds hds).value = Nat.ofDigits B ds :=
  sorry

/-- Membership iff for the normalized constructor: a number `r` is the represented value with
canonical digits `Nat.digits B r` exactly when `r = Nat.ofDigits B ds`. -/
theorem UnsignedBaseBRepresentation.mem_canonical_iff (B : ℕ) (hB : 1 < B) (ds : List ℕ)
    (hds : ∀ d ∈ ds, d < B) (r : ℕ) :
    (UnsignedBaseBRepresentation.canonical B hB ds hds).digits = Nat.digits B r ↔
      r = Nat.ofDigits B ds :=
  sorry

end Ch3

end
