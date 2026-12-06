/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Proposition_2_8_1

/-!
# Quadratic residues modulo `n` (Shoup, §11.10, Definition 11.8.1)

The source recalls the notion introduced in §2.8:

> An integer `a` is called a quadratic residue modulo a positive integer `n` if
> `gcd(a, n) = 1` and `a ≡ b ^ 2 (mod n)` for some integer `b`.

The notion is already owned by `Ch2.Proposition_2_8_1`: the `Prop` predicate
`ZMod.QuadraticResidue n a`, definitionally the mathlib square predicate `IsSquare (a : ZMod n)`;
the witness notion `ZMod.IsSquareRoot n b a`; and the coprimality clause, available as the
consequence `ZMod.QuadraticResidue.coprime`. This file does not redefine them; it only records the
recall as a labeled `#check` block.
-/

/-! Definition 11.8.1 (Shoup §11.10, recalling §2.8): an integer `a` is a quadratic residue modulo
a positive integer `n` if `gcd(a, n) = 1` and `a ≡ b ^ 2 (mod n)` for some integer `b`.

The three clauses are exposed atomically through the canonical owner:
`ZMod.QuadraticResidue n a` is the square condition, definitionally `IsSquare (a : ZMod n)`;
`ZMod.IsSquareRoot n b a` is the square-root witness, with `ZMod.QuadraticResidue.iff_exists_sq`
giving the existential reading `a ≡ b ^ 2 (mod n)` for some `b : ℤ`; and
`ZMod.QuadraticResidue.coprime` yields `Nat.Coprime a.natAbs n`. -/
#check ZMod.QuadraticResidue
#check ZMod.QuadraticResidue.iff_isSquare
#check ZMod.QuadraticResidue.iff_exists_sq
#check ZMod.QuadraticResidue.coprime
#check ZMod.IsSquareRoot
#check ZMod.IsSquareRoot.iff
