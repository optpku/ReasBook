/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Algebraic.Integral

/-!
# Exercise 16.10.5

"A computational introduction to number theory and algebra", §16.6 (*General properties of
extension fields*):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 462.


An algebraic extension `E / F` is mathlib's typeclass `Algebra.IsAlgebraic F E` (every element of
`E` is a root of a nonzero polynomial over `F`). For a tower of algebras `F → K → E` whose middle
term has no zero divisors (in particular for fields), the transitivity statement is the canonical
owner `Algebra.IsAlgebraic.trans`.
-/

@[expose] public section

namespace Ch16

variable (F K E : Type u) [Field F] [Field K] [Field E]
  [Algebra F K] [Algebra K E] [Algebra F E] [IsScalarTower F K E]
  [Algebra.IsAlgebraic F K] [Algebra.IsAlgebraic K E]

/- See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 462.
 -/
#check (Algebra.IsAlgebraic.trans (R := F) (S := K) (A := E) : Algebra.IsAlgebraic F E)

end Ch16
