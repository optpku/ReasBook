/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_4_AbsTrace
public import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Definition 20.5.1: the characteristic-`2` polynomial `M_k` of equal-degree factorization

Source §20.5 ("Equal degree factorization"), Shoup, *A Computational Introduction to Number Theory
and Algebra*. With `q = p ^ w` and `p = 2` (so `F` has characteristic `2` and `w ≥ 1`), the source
defines, for `k > 0`,

`M_k := ∑_{j = 0}^{wk - 1} X ^ (2 ^ j) ∈ F[X]`. (20.4)

The `p > 2` branch of Algorithm EDF only changes the choice of `M_k` (see `splittingPoly` in
`Ch20/Definition_20_5_8_Splitting.lean`). The underlying concrete polynomial is owned by
`EdFComplexity.absTracePolynomial` in `Ch20/Remark_20_5_4_AbsTrace.lean`; the declarations below
read it through the source coefficient field `F` and record the source formula (20.4).
-/

open Polynomial EdFComplexity

public section

universe u

namespace FiniteFieldProblem

/-- Definition 20.5.1 (equation (20.4)): in the `p = 2` case, with `q = p ^ w` the cardinality of
the coefficient field `F` (hence `w ≥ 1`), the polynomial `M_k = ∑_{j < wk} X ^ (2 ^ j) ∈ F[X]`.
This is the polynomial `EdFComplexity.absTracePolynomial w k` read through the coefficient ring
homomorphism `ZMod 2 → F`; the characteristic-`2` hypothesis makes this map well defined. -/
noncomputable def charTwoSplittingPolynomial (F : Type u) [CommRing F] [CharP F 2] (w k : ℕ) :
    F[X] :=
  (absTracePolynomial w k).map (ZMod.castHom (dvd_refl 2) F)

/-- Definition 20.5.1 (equation (20.4)): the source formula for `M_k`, namely
`M_k = ∑_{j < wk} X ^ (2 ^ j) ∈ F[X]`. -/
theorem charTwoSplittingPolynomial_eq_sum (F : Type u) [CommRing F] [CharP F 2] (w k : ℕ) :
    charTwoSplittingPolynomial F w k
      = ∑ j ∈ Finset.range (w * k), (X : F[X]) ^ (2 ^ j) :=
  sorry

/-- Definition 20.5.1: for the degenerate width `w = 0` (or `k = 0`), the sum (20.4) is empty and
`M_k = 0`. The algorithm itself only uses `w ≥ 1` and `k > 0`. -/
theorem charTwoSplittingPolynomial_zero_left (F : Type u) [CommRing F] [CharP F 2] (k : ℕ) :
    charTwoSplittingPolynomial F 0 k = 0 :=
  sorry

/-- Definition 20.5.1: the evaluation form of (20.4), namely `M_k(α) = ∑_{j < wk} α ^ (2 ^ j)` for
every `α` in the coefficient field `F`. -/
theorem charTwoSplittingPolynomial_eval (F : Type u) [CommRing F] [CharP F 2] (w k : ℕ)
    (α : F) :
    (charTwoSplittingPolynomial F w k).eval α
      = ∑ j ∈ Finset.range (w * k), α ^ (2 ^ j) :=
  sorry

end FiniteFieldProblem
