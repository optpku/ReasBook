/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_6_2_B2IterCost

/-!
# Proposition 20.6.2: the per-iteration cost of Algorithm B2's Stage 2

Statement entry for the pipeline item labeled `Proposition 20.6.2` (Shoup, *A Computational
Introduction to Number Theory and Algebra*, §20.5 "Factoring polynomials: Berlekamp's algorithm",
subsection "Stage 2: Splitting with a basis for `B`"). The source passage is the quick-and-dirty
running-time paragraph of Algorithm B2's Stage 2, preceding Theorem 20.11: on the monic square-free
input `f ∈ F[X]` of degree `ℓ` with `r` distinct irreducible factors and partial factorization `H`,
it records the cost of the three steps of one main-loop iteration and their sum,

* the cost of generating `g := c₁ g₁ + ⋯ + c_r g_r` is `O (r ℓ)`;
* for a given `h`, computing `β := [g]_h ∈ F[X]/(h)` is `O (ℓ deg (h))` and computing `M₁ (β)` is
  `O (deg (h)² len (q))`, so the number of operations in `F` performed in each iteration of the main
  loop is at most a constant times `r ℓ + ℓ Σ_{h ∈ H} deg (h) + len (q) Σ_{h ∈ H} deg (h)²`;
* this is `≤ 2 ℓ² + len (q) (Σ_{h ∈ H} deg (h))² = O (ℓ² len (q))`.

The three concrete operation counts (`generatorCost`, `reductionCost`, and the reused
`EdFComplexity.mkCost 1 · lenq`), the per-iteration total `perIterTotal`, and the reusable cost
bundle `B2IterCost` live in the reusable foundation `Ch20.Proposition_20_6_2_B2IterCost`; the two
labeled source-facing clauses are stated flat below as thin source-facing declarations with their
verbatim labels. The asymptotic clause (2) grows the field-size logarithm `lenq` with
`r`, `ℓ`, `H`, `deg` fixed and is the B2 counterpart of the Algorithm EDF per-iteration asymptotic
`EdFComplexity.iterationCost_isBigO` (`Ch20.Proposition_20_5_12`); it feeds the Stage-2 total of
Theorem 20.11 (`Ch20.Theorem_20_6_4_Stage2Cost`, `EdFComplexity.b2ExpectedOps`).
-/

open Filter Asymptotics

public section

namespace EdFComplexity

/-- Proposition 20.6.2 (1) (source: "the number of operations in `F` performed in each iteration of
the main loop is at most a constant times `r ℓ + ℓ Σ_{h ∈ H} deg (h) + len (q) Σ_{h ∈ H} deg (h)²
≤ 2 ℓ² + len (q) (Σ_{h ∈ H} deg (h))²`"): the concrete per-iteration operation count
`perIterTotal r ℓ lenq H deg` of Algorithm B2's Stage 2 is at most
`2 ℓ² + len (q) · (Σ_{h ∈ H} deg (h))²`. The source side conditions `hrl : r ≤ ℓ` (each of the `r`
distinct irreducible factors of the degree-`ℓ` input `f` has positive degree), `hcard : H.card ≤ r`
(the partial factorization `H` is drawn from those factors), and `hdegsum : Σ_{h ∈ H} deg (h) ≤ ℓ`
(the partial factors have total degree at most `deg f = ℓ`) supply the source absorption
`r ℓ + ℓ Σ_{h ∈ H} deg (h) ≤ 2 ℓ²`; the sum-of-squares step is
`EdFComplexity.sum_deg_sq_le_sq_sum_deg` of `Ch20.Remark_20_5_6_EDFBound`. -/
theorem perIterTotal_le (r ℓ lenq : ℕ) (H : Finset ℕ) (deg : ℕ → ℕ)
    (hrl : r ≤ ℓ) (hcard : H.card ≤ r) (hdegsum : perIterDegSum H deg ≤ ℓ) :
    perIterTotal r ℓ lenq H deg ≤ 2 * ℓ ^ 2 + lenq * (perIterDegSum H deg) ^ 2 :=
  sorry

/-- Proposition 20.6.2 (2) (source: "`= O (ℓ² len (q))`"): the per-iteration operation count
`perIterTotal r ℓ lenq H deg` of Algorithm B2's Stage 2, viewed as a function of the field-size
logarithm `lenq` as `lenq → ∞` with the degree `ℓ`, the factor count `r`, and the partial-factor
data `H`, `deg` fixed, is `=O[atTop]` of `len (q)`; here `lenq` is the field-size constant
`len (q)`, the bit length of `q = |F|`, so it carries the intrinsic side condition
`hlenq : 1 ≤ lenq` (without it the bound is false: at `lenq = 0` the right-hand side vanishes while
`perIterTotal` stays positive). This is the source's asymptotic reading of clause (1), and it uses
the same growth variable as the Algorithm EDF per-iteration asymptotic
`EdFComplexity.iterationCost_isBigO` (`Ch20.Proposition_20_5_12`); it feeds the Stage-2 total of
Theorem 20.11 (`Ch20.Theorem_20_6_4_Stage2Cost`, `EdFComplexity.b2ExpectedOps`). The source side
conditions `hrl : r ≤ ℓ` (each of the `r` distinct irreducible factors of the degree-`ℓ` input `f`
has positive degree), `hcard : H.card ≤ r` (the partial factorization `H` is drawn from those
factors), and `hdegsum : Σ_{h ∈ H} deg (h) ≤ ℓ` (the partial factors have total degree at most
`deg f = ℓ`) control the bound constant: the per-iteration total
`(r ℓ + ℓ Σ_{h ∈ H} deg (h)) + len (q) · Σ_{h ∈ H} deg (h)²` is the fixed coefficient
`Σ_{h ∈ H} deg (h)²` times `len (q)` up to a bounded term, and the source reports this as
`= O (ℓ² len (q))`, whose fixed coefficient `ℓ²` is an overestimate of `Σ_{h ∈ H} deg (h)²` that
does not depend on the growth variable `lenq`. -/
theorem perIterTotal_isBigO (r ℓ lenq : ℕ) (H : Finset ℕ) (deg : ℕ → ℕ)
    (hrl : r ≤ ℓ) (hcard : H.card ≤ r) (hdegsum : perIterDegSum H deg ≤ ℓ) (hlenq : 1 ≤ lenq) :
    (fun lenq : ℕ ↦ (perIterTotal r ℓ lenq H deg : ℝ)) =O[Filter.atTop]
      (fun lenq : ℕ ↦ (lenq : ℝ)) :=
  sorry

end EdFComplexity
