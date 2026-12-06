/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Remark 2.2.2: congruences behave like equalities under the basic operations

The source observes that congruence modulo `n` can be used much as ordinary equality: one may add,
subtract, or multiply both sides of a congruence by the same integer, and one may substitute a
congruent integer for another inside any arithmetic expression built from addition, subtraction,
and multiplication.

The congruence relation is mathlib's canonical `Int.ModEq`, written `a ≡ b [ZMOD n]`, whose
arithmetic laws `Int.ModEq.add`, `Int.ModEq.sub`, and `Int.ModEq.mul` already hold for every integer
modulus. The "simple arithmetic expressions" are represented by integer polynomials, evaluated in
one variable (`Polynomial.eval`) or in several variables (`MvPolynomial.eval`); this is the
canonical mathlib expression carrier rather than an ad hoc syntax. The label `Remark 2.2.2` is
attached to the one-variable substitution statement; the operational clauses are separate atomic
companions.
-/

public section

namespace Int.ModEq

/-- Remark 2.2.2: for any `n : ℤ`, if `a ≡ b [ZMOD n]` and `p` is an integer polynomial, then
substituting `a` or `b` into `p` gives congruent values, `p.eval a ≡ p.eval b [ZMOD n]`. This is the
substitution clause of the remark, with "simple arithmetic expression (involving addition,
subtraction, and multiplication)" represented by `Polynomial ℤ`. The source fixes `0 < n`; the
statement holds for every integer modulus, matching the owner `Int.ModEq`. -/
theorem polynomialCongruence {n a b : ℤ} (h : a ≡ b [ZMOD n]) (p : Polynomial ℤ) :
    p.eval a ≡ p.eval b [ZMOD n] :=
  sorry

/-- Congruent integers may be substituted in arithmetic expressions in several variables: if
`x i ≡ y i [ZMOD n]` for every `i : Fin k`, then `p.eval x ≡ p.eval y [ZMOD n]` for every
`p : MvPolynomial (Fin k) ℤ`. -/
theorem eval_subst {n : ℤ} {k : ℕ} {x y : Fin k → ℤ} (h : ∀ i, x i ≡ y i [ZMOD n])
    (p : MvPolynomial (Fin k) ℤ) :
    MvPolynomial.eval x p ≡ MvPolynomial.eval y p [ZMOD n] :=
  sorry

/-- If `a ≡ a' [ZMOD n]` and `b ≡ b' [ZMOD n]` then `a - b ≡ a' - b' [ZMOD n]`. The source
states this for `0 < n`; it holds for every integer modulus. -/
theorem sub_of_pos (a a' b b' n : ℤ) (hn : 0 < n) (ha : a ≡ a' [ZMOD n])
    (hb : b ≡ b' [ZMOD n]) :
    a - b ≡ a' - b' [ZMOD n] :=
  sorry

/-- Adding the same integer `c` to both sides of `a ≡ b [ZMOD n]` preserves the congruence,
`a + c ≡ b + c [ZMOD n]`. -/
theorem add_both_sides (a b c n : ℤ) (h : a ≡ b [ZMOD n]) :
    a + c ≡ b + c [ZMOD n] :=
  sorry

/-- Subtracting the same integer `c` from both sides of `a ≡ b [ZMOD n]` preserves the congruence,
`a - c ≡ b - c [ZMOD n]`. -/
theorem sub_both_sides (a b c n : ℤ) (h : a ≡ b [ZMOD n]) :
    a - c ≡ b - c [ZMOD n] :=
  sorry

/-- Multiplying both sides of `a ≡ b [ZMOD n]` by the same integer `c` preserves the congruence,
`a * c ≡ b * c [ZMOD n]`. -/
theorem mul_both_sides (a b c n : ℤ) (h : a ≡ b [ZMOD n]) :
    a * c ≡ b * c [ZMOD n] :=
  sorry

end Int.ModEq

-- Canonical-owner and reuse anchors for this item.
#check Int.ModEq.add
#check Int.ModEq.sub
#check Int.ModEq.mul
#check Int.ModEq.add_left
#check Int.ModEq.add_right
#check Int.ModEq.mul_left
#check Int.ModEq.mul_right
#check Polynomial.eval
#check MvPolynomial.eval
