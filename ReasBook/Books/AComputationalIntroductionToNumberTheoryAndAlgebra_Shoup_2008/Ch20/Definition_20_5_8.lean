/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_8_Splitting

/-!
# Definition 20.5.8: the `p > 2` splitting polynomial `Mₖ = X ^ ((qᵏ - 1) / 2) - 1`

Source entry for the pipeline item labeled `Definition 20.5.8` (equation (20.5) of §20.4.2
"Factoring polynomials: the Cantor–Zassenhaus algorithm", Shoup, *A Computational Introduction to
Number Theory and Algebra*).

Under the assumption `p > 2`, with `q = |F|` odd, the polynomial `Mₖ` is defined by
`Mₖ := X ^ ((qᵏ - 1) / 2) - 1 ∈ F[X]`; evaluated at `α ∈ E = F[X]/(f)` it satisfies
`Mₖ (α) ∈ {0, -1, -2}`, and its gcd with `f` splits the equal-degree factors as in the `p = 2`
case (`Σ_{j<k} X ^ (2 ^ j)`).

The concrete data owner `EdFComplexity.splittingPoly` (the polynomial itself) and its companion API
live in the sibling foundation `Ch20.Definition_20_5_8_Splitting`, which later §20.4.2/§20.5 items
(Algorithm B1/B2, the equal-degree splitting analysis) import directly. This file is the thin
source-facing entry recording the label and the formula, and re-exposing the polynomial through a
specialization to the source's field `F`.
-/

open Polynomial

public section

namespace EdFComplexity

-- Definition 20.5.8: under the assumption `p > 2`, with `q` odd, define the polynomial `Mₖ` by
-- `Mₖ := X ^ ((qᵏ - 1) / 2) - 1 ∈ F[X]`. (Shoup, equation (20.5).)
#check EdFComplexity.splittingPoly

/-- Definition 20.5.8, specialized to the source's coefficient field: for a finite field `F` of
order `q` (odd, as follows from the standing `p > 2`), `EdFComplexity.splittingPoly F q k` is the
splitting polynomial `Mₖ = X ^ ((qᵏ - 1) / 2) - 1 ∈ F[X]` of equation (20.5). -/
noncomputable abbrev splittingPolyField (F : Type u) [Field F] (q k : ℕ) : F[X] :=
  splittingPoly F q k

end EdFComplexity
