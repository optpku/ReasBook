/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Assumption_20_4_1_Hypothesis

/-!
# Definition 20.3.1: square-free polynomials

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §19.1, recalled at the
start of §20.3): a polynomial `f` over a field `F` is called *square-free* if it is not divisible by
the square of any polynomial of degree greater than zero (for `0 ≠ f`; every positive-degree square
divides the zero polynomial, which is not square-free).

The canonical owner of this notion is mathlib's `Squarefree`; the §20.4 project foundation
`Ch20/Assumption_20_4_1_Hypothesis.lean` already records it as the source-facing hypothesis
`EdFComplexity.IsSquarefreeInput`, together with the degree-based normal form for nonzero inputs.
The remainder of §20.3 (the SFD preprocessing algorithm and its correctness) is owned by
`Ch20/Algorithm_20_3_1_Sfd.lean` and `Ch20/Algorithm_20_3_1.lean`, not here.
-/

public section

/-
Definition 20.3.1. Square-free polynomials over a field: `f` is not divisible by the square of any
polynomial of degree greater than zero. The statement is recorded through the canonical mathlib
predicate `Squarefree`, the project abbrev `EdFComplexity.IsSquarefreeInput`, and the project's
source-faithful degree formulation (which needs `f ≠ 0`, since every positive-degree square divides
the zero polynomial).
-/
#check @_root_.Squarefree
#check @EdFComplexity.IsSquarefreeInput
#check @EdFComplexity.isSquarefreeInput_iff
#check @EdFComplexity.isSquarefreeInput_iff_no_positive_degree_sq_dvd

end
