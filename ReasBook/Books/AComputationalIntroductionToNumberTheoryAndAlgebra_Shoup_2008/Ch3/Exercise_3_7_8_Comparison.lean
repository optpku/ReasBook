/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.Basic
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Remark_3_7_9_Representation

/-!
# The sign-magnitude comparison algorithm for signed integers

Reusable foundation for `Ch3/Exercise_3_7_8.lean` (source Exercise 3.18, §3.3.4 Comparison).

The source stores a signed integer `a` as a sign bit together with the base-`B` digit vector of its
magnitude (§3.3.4, formalized in `Int.BaseBRepresentation`, `Int.baseBDigits`). Exercise 3.18 asks
for "an algorithm that compares two signed integers `a` and `b`, determining which of `a < b`,
`a = b`, or `a > b` holds".

The comparison reads the two sign bits first: opposite signs decide immediately (`a.sign < b.sign`
gives `a < b`), while equal signs require comparing the magnitudes `|a|` and `|b|`, and this
magnitude comparison is reversed when both integers are negative. The three-way outcome is the
canonical `Ordering` (`Ordering.lt`, `Ordering.eq`, `Ordering.gt`).

The reusable data owners are `Ch3.compareMagnitude`, the magnitude comparison of two natural numbers
(base-`B` digit vector lexicographic order, i.e. mathlib's `compare` on `ℕ`), and `Ch3.compareSignMagnitude`, the
sign-aware comparison of two signed integers given their sign bits. Both are deterministic
`Ordering`-valued functions with no proof obligation. Their unfolding companions
`compareMagnitude_def`/`compareSignMagnitude_def` expose the definitions for rewriting, and the
bridges `compareMagnitude_eq_compare`/`compareSignMagnitude_eq_compare` identify them with mathlib's
canonical `compare` on `ℕ` and on `ℤ`.
-/

public section

namespace Ch3

/-- Exercise 3.18, magnitude comparison core: comparing the magnitudes `|a|` and `|b|` of two
signed integers from their base-`B` digit vectors. Since a base-`B` digit vector is compared by
lexicographic order of its digits, this is mathlib's `compare m n`. It returns the three-way
outcome of `|a|` versus `|b|` as an `Ordering`. -/
def compareMagnitude (m n : ℕ) : Ordering :=
  compare m n

/-- `compareMagnitude m n` unfolds to the magnitude comparison `compare m n` of the base-`B`
digit vectors, exposing the definition for rewriting without unfolding internals. -/
theorem compareMagnitude_def (m n : ℕ) :
    compareMagnitude m n = (compare m n : Ordering) :=
  sorry

/-- `compareMagnitude` agrees with mathlib's `compare` on the magnitudes, i.e. the digit-vector
magnitude comparison is the canonical three-way comparison of the two magnitudes. -/
theorem compareMagnitude_eq_compare (m n : ℕ) :
    compareMagnitude m n = (compare m n : Ordering) :=
  sorry

/-- Exercise 3.18, the sign-magnitude comparison algorithm: comparing two signed integers `a` and
`b` from their sign bits `s = a.sign` and `t = b.sign`. Opposite signs decide immediately, equal
signs compare the magnitudes `|a|` and `|b|` and reverse the outcome when both integers are
negative. The result is the canonical three-way outcome `Ordering.lt`/`Ordering.eq`/`Ordering.gt`
of `a < b`, `a = b`, `a > b`. -/
def compareSignMagnitude (s t : ℤ) (m n : ℕ) : Ordering :=
  if s < t then Ordering.lt
  else if t < s then Ordering.gt
  else if s < 0 then (compareMagnitude m n).swap
  else compareMagnitude m n

/-- `compareSignMagnitude s t m n` unfolds to the sign-branch form: opposite signs decide
immediately, equal signs compare the magnitudes `m` and `n`, reversing the outcome when both sign
bits are negative. -/
theorem compareSignMagnitude_def (s t : ℤ) (m n : ℕ) :
    compareSignMagnitude s t m n =
      (if s < t then Ordering.lt
       else if t < s then Ordering.gt
       else if s < 0 then (compareMagnitude m n).swap
       else compareMagnitude m n) :=
  sorry

/-- Exercise 3.18, correctness of the sign-magnitude comparison algorithm: when the sign bits are
those of `a` and `b` and the magnitudes are `|a|` and `|b|`, the routine reproduces mathlib's
canonical three-way comparison `compare a b`, so it determines which of `a < b`, `a = b`, or
`a > b` holds. -/
theorem compareSignMagnitude_eq_compare {a b : ℤ} (m n : ℕ)
    (hs : a.sign = if a < 0 then (-1 : ℤ) else if 0 < a then 1 else 0)
    (ht : b.sign = if b < 0 then (-1 : ℤ) else if 0 < b then 1 else 0)
    (hm : m = a.natAbs) (hn : n = b.natAbs) :
    compareSignMagnitude a.sign b.sign m n = (compare a b : Ordering) :=
  sorry

end Ch3

end
