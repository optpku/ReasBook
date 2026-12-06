/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.RingTheory.Polynomial.Quotient
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Remark_21_3_2_AksCongruence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch21.Exercise_21_3_1

/-!
# The step-5 congruence family of Algorithm AKS (Shoup Proposition 21.3.2, §21.2.2)

Shoup, Chapter 21, Proposition 21.3.2: the assumption that none of the tests in step 5 of
Algorithm AKS fail means that in `ZMod n[X]` the congruences
`(X + j)^n ≡ X^n + j (mod X^r − 1)` hold for `j = 1, …, 2·len(n)·⌊r^(1/2)⌋ + 1`.

The step-5 test is `AKS.aksCongruence n r j` (equality of the images in `ZMod n[X] ⧸ (X^r − 1)`),
the loop range `1, …, aksLoopBound n r` uses `aksLoopBound n r = 2 * Nat.size n * Nat.sqrt r + 1`,
and the family is owned as `AKS.StepFiveCongruences n r`. This module relates that family to the
`0`-inclusive range `j ≤ aksLoopBound n r` and exposes the unfolded congruence form.
-/

public section

namespace AKS

open AKS

/-- The `j = 0` endpoint of the source range: in `ZMod n[X] ⧸ (X^r − 1)` the images of `X^n` and
`X^n + 0` coincide, so `AKS.aksCongruence n r 0` holds. -/
theorem aksCongruence_zero (n r : ℕ) : aksCongruence n r 0 :=
  sorry

/-- Proposition 21.3.2: if none of the tests in step 5 of Algorithm AKS fail, i.e. every
`j = 1, …, 2·len(n)·⌊r^(1/2)⌋ + 1` satisfies `AKS.aksCongruence n r j` in `ZMod n[X] ⧸ (X^r − 1)`,
then in `ZMod n[X]` the congruences `(X + j)^n ≡ X^n + j (mod X^r − 1)` hold for every
`j ≤ 2·len(n)·⌊r^(1/2)⌋`, with `len(n) = Nat.size n` and `⌊r^(1/2)⌋ = Nat.sqrt r`. -/
theorem aksCongruence_family_of_stepFive (n r : ℕ) (h : StepFiveCongruences n r) :
    ∀ j, j ≤ aksLoopBound n r → aksCongruence n r j :=
  sorry

/-- Proposition 21.3.2, converse direction: the source congruence family for every
`j ≤ 2·len(n)·⌊r^(1/2)⌋` (including the trivial case `j = 0`) is equivalent to the step-5 loop
condition that all tests `j = 1, …, aksLoopBound n r` pass. -/
theorem aksCongruence_family_iff_stepFive (n r : ℕ) :
    (∀ j, j ≤ aksLoopBound n r → aksCongruence n r j) ↔
      StepFiveCongruences n r :=
  sorry

/-- The unfolded form of Proposition 21.3.2: under the step-5 hypothesis, for every
`j ≤ 2·len(n)·⌊r^(1/2)⌋` the polynomials `(X + j)^n` and `X^n + j` have equal images in the
quotient ring `ZMod n[X] ⧸ (X^r − 1)`. -/
theorem aksCongruence_family_iff_quotient (n r : ℕ) (h : StepFiveCongruences n r) :
    ∀ j, j ≤ aksLoopBound n r →
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial (ZMod n))))
          ((Polynomial.X + Polynomial.C (j : ZMod n)) ^ n)
        = Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ r - 1} : Set (Polynomial (ZMod n))))
          (Polynomial.X ^ n + Polynomial.C (j : ZMod n)) :=
  sorry

end AKS

end
