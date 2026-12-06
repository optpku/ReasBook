/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch19.Remark_19_4_2_Conjugates
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Minpoly.Basic

/-!
# Exercise 19.4.5: conjugate translates force a degree divisible by `p`

The source (numbered EXERCISE 19.10 in the text) states that if `E` is a finite
extension of a finite field `F` of characteristic `p`, and `α : E`, `0 ≠ a : F` have
`α` and `α + a` conjugate over `F`, then `p` divides the degree of `α` over `F`.

Conjugacy over `F` is expressed through the Frobenius automorphism
`FiniteField.frobeniusAlgEquivOfAlgebraic F E` and the project relation
`Ch19.Remark_19_4_2.IsConjugate`; the degree of `α` over `F` is
`(minpoly F α).natDegree`.
-/

public section

universe u

namespace Ch19.Exercise_19_4_5

variable {F : Type u} {E : Type u} [Field F] [Fintype F] [Field E] [Finite E]
  [Algebra F E] [Algebra.IsAlgebraic F E] (p : ℕ) [Fact p.Prime] [CharP F p]

/-- Exercise 19.4.5. Let `E` be a finite extension of a finite field `F` of
characteristic `p`. If `α : E` and `0 ≠ a : F` are such that `α + a` and `α` are
conjugate over `F`, i.e. `α + a` is a Frobenius iterate of `α`, then `p` divides the
degree of `α` over `F`, namely `(minpoly F α).natDegree`. -/
theorem char_dvd_natDegree_minpoly_of_conjugate_add (α : E) (a : F) (ha : a ≠ 0)
    (h : Ch19.Remark_19_4_2.IsConjugate
      (FiniteField.frobeniusAlgEquivOfAlgebraic F E) (α + algebraMap F E a) α) :
    p ∣ (minpoly F α).natDegree := sorry

end Ch19.Exercise_19_4_5
