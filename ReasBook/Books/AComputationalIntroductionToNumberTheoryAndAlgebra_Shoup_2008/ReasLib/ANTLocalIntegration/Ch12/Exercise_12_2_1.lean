/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.LegendreSymbol.ZModChar
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Theorem_12_2_1

/-!
# Exercise 12.2.1 (Shoup, §12.2 "The Jacobi symbol")

After Theorem 12.2.1 the source records three parity criteria for odd integers `m`, `n`:

* `(-1) ^ ((n - 1) / 2) = 1 ↔ n ≡ 1 (mod 4)`;
* `(-1) ^ ((n ^ 2 - 1) / 8) = 1 ↔ n ≡ ±1 (mod 8)`;
* `(-1) ^ (((m - 1) / 2) * ((n - 1) / 2)) = 1 ↔ m ≡ 1 (mod 4) or n ≡ 1 (mod 4)`.

The item then begins: "Suppose `a` is a quadratic residue modulo `n`", and the passage continues
with the fact that such an `a` satisfies `J(a | n) = 1`, together with the remark that the
converse is false.

Translation dictionary: `J(a | n)` is `jacobiSym a n`; congruence to a residue `r` modulo `k` is
the hypothesis `n % k = r` on the natural representative `n`; "`a` is a quadratic residue modulo
`n`" is the predicate `IsQuadraticResidue a n`, namely `IsSquare (a : ZMod n)` together with
`Int.gcd a n = 1`, with the square-root certificate exposed by `isQuadraticResidue_iff`. The
source exponents are kept verbatim as natural-number division, which for odd `n` is exact.

The conclusive implication is a thin bridge to the canonical mathlib facts `jacobiSym.sq_one'`
and `jacobiSym.mod_left'`; the parity criteria are elementary sign facts about integer powers.
Only the forward direction `quadraticResidue_jacobiSym_eq_one` is stated: the converse is false
and is not claimed here.
-/

open NumberTheorySymbols

public section

namespace jacobiSym

/-- Exercise 12.2.1 (1): for an odd natural number `n`,
`(-1) ^ ((n - 1) / 2) = 1` if and only if `n ≡ 1 (mod 4)`. The hypothesis `Odd n` makes
`(n - 1) / 2` the source's exact exponent. -/
theorem odd_neg_one_pow_eq_one_iff_mod_four (n : ℕ) (hn : Odd n) :
    (-1 : ℤ) ^ ((n - 1) / 2) = 1 ↔ n % 4 = 1 := sorry

/-- Exercise 12.2.1 (2): for an odd natural number `n`,
`(-1) ^ ((n ^ 2 - 1) / 8) = 1` if and only if `n ≡ ±1 (mod 8)`, written as
`n % 8 = 1 ∨ n % 8 = 7`. The hypothesis `Odd n` makes `(n ^ 2 - 1) / 8` the source's
exact exponent. -/
theorem odd_neg_one_pow_sq_div_eight_eq_one_iff (n : ℕ) (hn : Odd n) :
    (-1 : ℤ) ^ ((n ^ 2 - 1) / 8) = 1 ↔ n % 8 = 1 ∨ n % 8 = 7 := sorry

/-- Exercise 12.2.1 (3): for odd integers `m`, `n`,
`(-1) ^ (((m - 1) / 2) * ((n - 1) / 2)) = 1` if and only if `m ≡ 1 (mod 4)` or
`n ≡ 1 (mod 4)`. -/
theorem odd_quadratic_reciprocity_exponent_eq_one_iff (m n : ℕ) (hm : Odd m) (hn : Odd n) :
    (-1 : ℤ) ^ ((m - 1) / 2 * ((n - 1) / 2)) = 1 ↔ m % 4 = 1 ∨ n % 4 = 1 := sorry

/-- Exercise 12.2.1 (4): `a` is a quadratic residue modulo `n` when `a` is a square in
`ZMod n` and coprime to `n`. -/
def IsQuadraticResidue (a : ℤ) (n : ℕ) : Prop :=
  IsSquare (a : ZMod n) ∧ Int.gcd a n = 1

/-- Exercise 12.2.1 (5): the square-root certificate form of `IsQuadraticResidue`, namely
`a ≡ b ^ 2 (mod n)` for some integer `b` together with `Int.gcd a n = 1`. -/
theorem isQuadraticResidue_iff (a : ℤ) (n : ℕ) :
    IsQuadraticResidue a n ↔ ∃ b : ℤ, (b : ZMod n) ^ 2 = (a : ZMod n) ∧ Int.gcd a n = 1 := sorry

/-- Exercise 12.2.1: if `a` is a quadratic residue modulo an odd positive integer `n`, then the
Jacobi symbol `J(a | n)` equals `1`. The converse is false and is not asserted. -/
theorem quadraticResidue_jacobiSym_eq_one (n : ℕ) (hnp : 0 < n) (hn : Odd n) (a : ℤ)
    (ha : IsQuadraticResidue a n) :
    J(a | n) = 1 := sorry


/-- The sign tests apply also to negative odd integers. -/
theorem odd_int_neg_one_pow_eq_one_iff_mod_four (n : ℤ) (hn : Odd n) :
    (((-1 : ℤˣ) ^ ((n - 1) / 2) : ℤˣ) : ℤ) = 1 ↔ n % 4 = 1 := by sorry

theorem odd_int_neg_one_pow_sq_div_eight_eq_one_iff (n : ℤ) (hn : Odd n) :
    (((-1 : ℤˣ) ^ ((n ^ 2 - 1) / 8) : ℤˣ) : ℤ) = 1 ↔ n % 8 = 1 ∨ n % 8 = 7 := by sorry

theorem odd_int_reciprocity_exponent_eq_one_iff (m n : ℤ) (hm : Odd m) (hn : Odd n) :
    (((-1 : ℤˣ) ^ (((m - 1) / 2) * ((n - 1) / 2)) : ℤˣ) : ℤ) = 1 ↔
      m % 4 = 1 ∨ n % 4 = 1 := by sorry

end jacobiSym
