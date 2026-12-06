/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Assumption_20_4_1_Hypothesis

/-!
# Assumption 20.4.1: square-free input for the Cantor–Zassenhaus algorithm

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 548.

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF pp. 548, 556.




Here `F` is the finite field of §20 and "square-free" is the source's §19 notion: a nonzero
`f ∈ F[X]` is not divisible by the square of any polynomial of positive degree, equivalently
`0 < g.natDegree → ¬ g ^ 2 ∣ f` for all `g : F[X]`. For nonzero `f` that notion is the canonical
mathlib predicate `Squarefree f` on `F[X]` (`Squarefree 0` is false, while the displayed condition
holds vacuously at `f = 0`); the §20.4 standing hypothesis is the thin bridge predicate
`EdFComplexity.IsSquarefreeInput`, owned (with its normal-form API, including the source reading
`isSquarefreeInput_iff_no_positive_degree_sq_dvd`) by the reusable foundation
`Ch20.Assumption_20_4_1_Hypothesis`. The two stages of the algorithm (Distinct Degree
Factorization, then Equal Degree Factorization) are described in prose in the same §20.4 and are
not formalized here.
-/


universe u

namespace EdFComplexity

-- Assumption 20.4.1, canonical anchors: the square-free notion of the source is the library owner
-- `Squarefree` on `F[X]`, and the §20.4 standing hypothesis is the bridge predicate
-- `EdFComplexity.IsSquarefreeInput`.
#check @Squarefree
#check @EdFComplexity.IsSquarefreeInput

/-- Assumption 20.4.1: for the Cantor–Zassenhaus factorization algorithm over the finite field `F`,
the input polynomial `f ∈ F[X]` is assumed square-free. The hypothesis is the source-facing bridge
predicate `EdFComplexity.IsSquarefreeInput`, which unfolds to the canonical mathlib predicate
`Squarefree f`. -/
public theorem assumption_20_4_1_squarefree (F : Type u) [Field F] {f : Polynomial F}
    (h : EdFComplexity.IsSquarefreeInput f) : Squarefree f :=
  sorry

end EdFComplexity


-- Anchor checks for the reusable §20.4 hypothesis owner namespace this item exposes.
#check @EdFComplexity.isSquarefreeInput_iff
#check @EdFComplexity.isSquarefreeInput_of_squarefree
#check @EdFComplexity.IsSquarefreeInput.squarefree
#check @EdFComplexity.IsSquarefreeInput.degree_pos
