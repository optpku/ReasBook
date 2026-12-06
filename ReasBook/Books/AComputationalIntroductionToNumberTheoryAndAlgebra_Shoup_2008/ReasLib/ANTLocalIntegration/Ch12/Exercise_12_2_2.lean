/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Theorem_12_2_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_2_1

/-!
# Exercise 12.2.2 (Shoup, §12.2 "The Jacobi symbol")

If `a` is a quadratic residue modulo `n`, so that `a ≡ b ^ 2 [ZMOD (n : ℤ)]` with
`gcd a n = 1 = gcd b n`, then `J(a | n) = 1`: by Theorem 12.2.1 (3) and (1),
`J(a | n) = J(b ^ 2 | n) = J(b | n) ^ 2`, and the latter is `1` by `jacobiSym.sq_one'`.

Translation dictionary: `J(a | n)` is `jacobiSym a n`; "`a ≡ b ^ 2 (mod n)`" is the
`ZMod n` equation `(b : ZMod n) ^ 2 = (a : ZMod n)`; the coprimality conditions are
`Int.gcd a n = 1` and `Int.gcd b n = 1`. "`n` is an odd positive integer" is stated as
`0 < n` together with `Odd n`, as in Theorem 12.2.1.

The canonical facts underlying the conclusion are `jacobiSym.mod_left'` (congruence invariance
in the numerator) and `jacobiSym.sq_one'` (a coprime square has symbol `1`); the project
bridges are `Ch12.jacobiSym.eq_of_modEq` and `jacobiSym.quadraticResidue_jacobiSym_eq_one`
(Exercise 12.2.1, the same conclusion). The source also notes that the converse fails:
`J(a | n) = 1` does not imply that `a` is a quadratic residue modulo `n` (see Exercise 12.3).
A concrete counterexample is 2 modulo 15.
-/

open NumberTheorySymbols

public section

namespace Ch12

/-- Exercise 12.2.2: if `a` is a quadratic residue modulo an odd positive integer `n`, presented
as `(b : ZMod n) ^ 2 = (a : ZMod n)` with both `a` and `b` coprime to `n`, then the Jacobi
symbol `J(a | n)` equals `1`. The converse (that `J(a | n) = 1` implies `a` is a quadratic
residue) is false and is not asserted; see Exercise 12.3. -/
theorem jacobiSym_eq_one_of_quadraticResidue (n : ℕ) (hnp : 0 < n) (hn : Odd n) (a b : ℤ)
    (hsq : (b : ZMod n) ^ 2 = (a : ZMod n)) (hcop_a : Int.gcd a n = 1)
    (hcop_b : Int.gcd b n = 1) :
    J(a | n) = 1 := sorry


/-- The converse fails, already for the unit 2 modulo 15. -/
theorem jacobiSym_one_without_quadraticResidue :
    J((2 : ℤ) | 15) = 1 ∧ ¬ jacobiSym.IsQuadraticResidue 2 15 := by sorry

end Ch12
