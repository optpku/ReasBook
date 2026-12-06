/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_4_1_DdfOutput
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_4_3_EqualDegreeAlgorithm

/-!
# Remark 20.4.2: equal degree factorization refines a DDF factor

Source Remark 20.4.2 (§20.4, Cantor--Zassenhaus). Each factor `g` produced in the distinct degree
factorization stage is a product of distinct monic irreducible polynomials of common degree `k`
(`EdFComplexity.IsDistinctDegreeFactorOf g k`). Running equal degree factorization on a
corresponding input `I : EqualDegreeInput g g.natDegree k r` whose factor family is exactly the
degree-`k` irreducibles of `g`, i.e. `I.factors = IsDistinctDegreeFactorOf.toFinset g k`, returns
exactly those irreducibles.

The textbook phrasing is recovered by:

* `remark_20_4_2_equalDegree_refines`: the EDF output carrier is exactly the set of degree-`k`
  monic irreducibles of `g`;
* `remark_20_4_2_equalDegree_factorization_mem`: every member of the EDF output carrier is a monic
  irreducible polynomial of degree `k`;
* `remark_20_4_2_equalDegree_factorization_prod`: the EDF output carrier multiplies to `g`;
* `remark_20_4_2_equalDegree_complete`: the bundled EDF algorithm's computed factor set on a
  DDF factor is exactly the degree-`k` irreducibles of `g`.
-/

open Polynomial

public section

universe u

namespace EdFComplexity

variable {F : Type u} [Field F] [DecidableEq F[X]]
variable {g : F[X]} {k r : ℕ}

/-- Remark 20.4.2: equal degree factorization refines a distinct degree factor. If `g` is a DDF
factor of degree `k` (a product of degree-`k` monic irreducibles) and the equal degree input `I`
has factor family exactly the degree-`k` monic irreducibles of `g`, then the equal degree
factorization output `E` returns exactly those irreducibles, i.e.
`E.carrier = IsDistinctDegreeFactorOf.toFinset g k`. -/
theorem remark_20_4_2_equalDegree_refines (h : IsDistinctDegreeFactorOf g k)
    (I : EqualDegreeInput g g.natDegree k r)
    (hI : I.factors = IsDistinctDegreeFactorOf.toFinset g k)
    (E : EqualDegreeFactorization I) :
    E.carrier = IsDistinctDegreeFactorOf.toFinset g k :=
  sorry

/-- Remark 20.4.2 (1): each factor produced in the distinct degree factorization stage is further
factored into its irreducible factors: every member of the EDF output carrier is a monic
irreducible polynomial of common degree `k`. -/
theorem remark_20_4_2_equalDegree_factorization_mem (h : IsDistinctDegreeFactorOf g k)
    (I : EqualDegreeInput g g.natDegree k r)
    (hI : I.factors = IsDistinctDegreeFactorOf.toFinset g k)
    (E : EqualDegreeFactorization I) :
    ∀ f ∈ E.carrier, f.Monic ∧ Irreducible f ∧ f.natDegree = k :=
  sorry

/-- Remark 20.4.2 (2): each factor produced in the distinct degree factorization stage is further
factored into its irreducible factors: the EDF output carrier multiplies to `g`. -/
theorem remark_20_4_2_equalDegree_factorization_prod (h : IsDistinctDegreeFactorOf g k)
    (I : EqualDegreeInput g g.natDegree k r)
    (hI : I.factors = IsDistinctDegreeFactorOf.toFinset g k)
    (E : EqualDegreeFactorization I) :
    E.carrier.prod (fun f ↦ f) = g :=
  sorry

/-- Remark 20.4.2 (3): the bundled equal degree algorithm, applied to an input whose factor
family is exactly the degree-`k` irreducibles of the DDF factor `g`, computes exactly those
irreducibles of `g`. -/
theorem remark_20_4_2_equalDegree_complete (h : IsDistinctDegreeFactorOf g k)
    (I : EqualDegreeInput g g.natDegree k r)
    (hI : I.factors = IsDistinctDegreeFactorOf.toFinset g k)
    (A : EqualDegreeAlgorithm I) :
    (A.equalDegreeFactorization I).carrier = IsDistinctDegreeFactorOf.toFinset g k :=
  sorry

end EdFComplexity
