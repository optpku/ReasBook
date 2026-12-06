/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_4_1_DdfOutput

/-!
# Remark 20.5.2: correctness of Algorithm DDF

Source Remark 20.5.2 (§20.4.1 "Distinct degree factorization", Shoup, *A Computational
Introduction to Number Theory and Algebra*): the correctness of Algorithm DDF follows from the
discussion above.

The concrete computation, its monic square-free positive-degree input bundle, and its output
predicate are owned by `Ch20.Remark_20_5_1_DdfLoop` and `Ch20.Remark_20_4_1_DdfOutput`. This file
records the source correctness claim over those existing owners: on the finite field `F`, every
pair output by Algorithm DDF is a distinct degree factor, and the product of the output factors
reconstructs the input up to association.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F]

variable [Fintype F] [DecidableEq F[X]] in
/-- Remark 20.5.2 (1): correctness of Algorithm DDF, entry shape. Every pair `(g, k)` in the source
output list `remark_20_5_1_ddfFactors D` of Algorithm DDF on a `DdfLoop` input is a product of
distinct irreducibles of the common degree `k`, with `g` monic; this specializes the general
output theorem `ddfFactorList_isDistinctDegreeFactorOf` to the finite-field exponent
`Fintype.card F`. -/
theorem remark_20_5_2_ddfFactors_spec (D : DdfLoop F) (p : F[X] × Nat)
    (hp : p ∈ remark_20_5_1_ddfFactors D) : IsDistinctDegreeFactorOf p.1 p.2 :=
  sorry

variable [Fintype F] [DecidableEq F[X]] in
/-- Remark 20.5.2 (2): correctness of Algorithm DDF, coverage. The product of the output factors
in the source output list `remark_20_5_1_ddfFactors D` reconstructs the input polynomial `f` up
to association. -/
theorem remark_20_5_2_ddfFactors_cover (D : DdfLoop F) :
    Associated ((remark_20_5_1_ddfFactors D).map Prod.fst).prod D.f :=
  sorry

end EdFComplexity

end
