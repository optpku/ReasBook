/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_4_1_DdfOutput

/-!
# Exercise 20.5.1: distinct degree factorization output

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §20.4.1, Exercise
20.5.1): given a monic square-free polynomial `f ∈ F[X]` of degree `ℓ > 0` over a finite field `F`
with `q` elements, produce a list of pairs `(g, k)` such that each `g` is the product of the monic
irreducible factors of `f` of degree exactly `k`, and the product of the `g`'s is `f`.
The source's gcd ladder `gcd(X^(q^k) - X, f)` with the already-removed lower-degree factors is
the computation encoded by `ddfFactorList` and its finite-field specialization
`remark_20_5_1_ddfFactors`; the output condition is the canonical owner
`IsDistinctDegreeFactorOf`. This file records the source's two output clauses over those owners.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F] [Fintype F] [DecidableEq F[X]]

/-- Exercise 20.5.1: the distinct degree factorization list `remark_20_5_1_ddfFactors D` of the
monic square-free positive-degree input `D.f` over a finite field is a list of pairs `(g, k)` such
that each `g` is a product of distinct monic irreducible polynomials of degree exactly `k`, and
the product of the `g`'s over the list recovers `f` up to association. -/
theorem exercise_20_5_1 (D : DdfLoop F) :
    (∀ p ∈ remark_20_5_1_ddfFactors D, IsDistinctDegreeFactorOf p.1 p.2) ∧
      Associated ((remark_20_5_1_ddfFactors D).map Prod.fst).prod D.f :=
  sorry

end EdFComplexity

end
