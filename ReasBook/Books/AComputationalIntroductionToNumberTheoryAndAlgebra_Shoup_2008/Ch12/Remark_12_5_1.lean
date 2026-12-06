/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.QuadraticResidue.Existence

/-!
# Computing square roots modulo `n` (Shoup, §12.5 opening)

The section is introduced as follows:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 368.


Translation: the hypothesis "`a` is a quadratic residue modulo `n`" is the existing owner
`ZMod.QuadraticResidue n a` of `Ch2/Proposition_2_8_1.lean`, and "`b` is a square root of `a`
modulo `n`" is `ZMod.IsSquareRoot n b a`, i.e. `b ^ 2 ≡ a (mod n)`. The remark asserts that the
problem is well-posed: under the residue hypothesis the searched-for integer `b` exists. The
statement is owned by `ZMod.exists_isSquareRoot_of_quadraticResidue` in
`ReasLib/NumberTheory/QuadraticResidue/Existence.lean`; the algorithmic content of §12.5 is left
to the later items, and the bridge to the source's residue-class reading is
`ZMod.QuadraticResidue.iff_exists_isSquareRoot`.
-/

/- Remark 12.5.1: For integers `a` and `n` with `a` a quadratic residue modulo `n`, there is an
integer `b` that is a square root of `a` modulo `n`, i.e. `b ^ 2 ≡ a (mod n)`. -/
#check (ZMod.exists_isSquareRoot_of_quadraticResidue :
  ∀ {n : ℕ} {a : ℤ}, ZMod.QuadraticResidue n a → ∃ b : ℤ, ZMod.IsSquareRoot n b a)
