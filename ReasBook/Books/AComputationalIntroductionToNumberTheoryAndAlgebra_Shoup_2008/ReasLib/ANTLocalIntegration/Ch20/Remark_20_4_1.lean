/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_4_1_DdfOutput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_1_DdfLoop
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Exercise_20_5_2_EqualDegreeFactorization
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_4_2

/-!
# Remark 20.4.1: distinct degree factorization

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 548.






The output-shape predicate `EdFComplexity.IsDistinctDegreeFactorOf` and the companions for the
computed list `EdFComplexity.ddfFactorList` live in `Ch20.Remark_20_4_1_DdfOutput`; the whole
Algorithm DDF computation lives in `Ch20.Remark_20_5_1_DdfLoop`, and its correctness is the
subject of Proposition 20.5.2. This file states the remark's clauses over those concrete data.

The second stage of the remark — factoring each DDF output factor `g` of common degree `k` into its
irreducibles by equal degree factorization — is stated in `Ch20.Remark_20_4_2` over an equal
degree input `I` with `I.factors = IsDistinctDegreeFactorOf.toFinset g k`
(`remark_20_4_2_equalDegree_factorization_mem`, `remark_20_4_2_equalDegree_factorization_prod`);
it is not re-stated here for an unrelated equal degree input.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F]

section DdfList

variable [DecidableEq F[X]] in
/-- Remark 20.4.1 (1): every pair `(g, k)` output by distinct degree factorization is a product of
distinct irreducibles of the common degree `k`, with `g` monic. -/
theorem remark_20_4_1_ddfFactorList_spec [Fintype F] (q : Nat)
    (hq : q = Fintype.card F) (D : DdfLoop F)
    (p : F[X] × Nat) (hp : p ∈ ddfFactorList q D) : IsDistinctDegreeFactorOf p.1 p.2 :=
  sorry

variable [DecidableEq F[X]] in
/-- Remark 20.4.1 (2): the common degree `k` of the irreducibles multiplying an output factor `g`
is determined by `g`: the multiset of degrees of the irreducibles of `g` is `k` repeated once per
irreducible factor of `g`. -/
theorem remark_20_4_1_ddfFactorList_degrees [Fintype F] (q : Nat)
    (hq : q = Fintype.card F) (D : DdfLoop F)
    (p : F[X] × Nat) (hp : p ∈ ddfFactorList q D) :
    irreducibleFactorDegrees p.1 =
      Multiset.replicate (UniqueFactorizationMonoid.factors p.1).card p.2 :=
  sorry

variable [Fintype F] [DecidableEq F[X]] in
/-- Remark 20.4.1 (3): the input polynomial is decomposed into the output factors, i.e. the
product of the `g` over the output pairs `(g, k)` is `f` (for the exponent `q = |F|`). -/
theorem remark_20_4_1_ddfFactorList_cover (D : DdfLoop F) :
    Associated ((ddfFactorList (Fintype.card F) D).map Prod.fst).prod D.f :=
  sorry

end DdfList

end EdFComplexity

end
