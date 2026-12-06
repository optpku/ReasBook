/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_6
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_7_LoopLength
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_12

/-!
# Proposition 20.5.9: the expected running time of Algorithm EDF, first estimate

Statement entry for the pipeline item labeled `Proposition 20.5.9` (Shoup, *A Computational
Introduction to Number Theory and Algebra*, §20.4.2 "Factoring polynomials: the Cantor–Zassenhaus
algorithm"). In the case `p = 2`, on input `f, k` with `f ∈ F[X]` monic of degree `ℓ > 0` a product
of `r := ℓ / k` distinct monic irreducibles each of degree `k`, the passage records:

* the cost of each iteration of the main loop is `O (k ℓ² len (q))` operations in `F`;
* combined with `E[L] = O (len (r))`, the expected number of operations in `F` for the entire
  algorithm is `O (len (r) k ℓ² len (q))`.

This estimate is better than the quick-and-dirty bound `quickDirtyOps` of `Remark 20.5.6` but falls
short of Theorem 20.7's `O (k ℓ² len (q))`; the source states that further work ("we have to work a
little harder") is needed for the latter.

The per-iteration cost `iterationCost` and its asymptotic bound are owned by
`Ch20.Remark_20_5_6_EDFBound` / `Ch20.Proposition_20_5_12`, and the loop length expectation `E[L]`
with `E[L] = O (len (r))` is owned by `Ch20.Proposition_20_5_7_LoopLength`; this file consumes
those owners, with `len` read through the repository's `Nat.size` bit-length owner. Clause (1) is
stated under the degree hypotheses `hdeg`/`hℓ` of the deterministic bound `iterationCost_le`, and
clause (2) bounds the concrete expected operation count `totalIterationCost` (the expectation
`E[L]` times the per-iteration cost), not the product of `E[L]` with the per-iteration bound. This
is the earlier `len (r)`-order estimate; Theorem 20.7's sharper `O (k ℓ² len (q))` is not stated
here.
-/

open Filter Asymptotics

public section

namespace EdFComplexity

/-- Proposition 20.5.9 (1) (source: "the cost of each iteration of the main loop is
`O (k ℓ² len (q))` operations in `F`"): the per-main-loop-iteration operation count
`iterationCost k lenq H deg = k · len (q) · Σ_{h ∈ H} deg (h)²` of Algorithm EDF is `=O[atTop]` of
`k · (ℓ : ℝ)² · len (q)` as the field-size logarithm `lenq → ∞`. The source side conditions are the
same as for the deterministic bound `iterationCost_le`: the degrees are nonnegative
(`hdeg : ∀ h ∈ H, 0 ≤ deg h`) and `ℓ` is the total degree of the partial factorization `H`
(`hℓ : totalDegree H deg = ℓ`), so that `Σ_{h ∈ H} deg (h)² ≤ ℓ²`. This is the per-iteration bound
of the passage, owned by `EdFComplexity.iterationCost_isBigO` (`Ch20.Proposition_20_5_12`); no
second owner is introduced. -/
theorem perIteration_isBigO (k : ℕ) (ℓ : ℕ) (H : Finset ℕ) (deg : ℕ → ℝ)
    (hdeg : ∀ h ∈ H, 0 ≤ deg h) (hℓ : totalDegree H deg = (ℓ : ℝ)) :
    (fun lenq : ℕ ↦ iterationCost k lenq H deg) =O[Filter.atTop]
      (fun lenq : ℕ ↦ (k : ℝ) * (ℓ : ℝ) ^ 2 * (lenq : ℝ)) :=
  sorry

/-- The concrete per-iteration operation count `totalIterationCost` of a run of Algorithm EDF in the
case `p = 2`, as a function of the factor count `r := ℓ / k`: the loop-length expectation
`E[L] = expectedLoopIters r` weighted by the per-iteration cost `iterationCost k lenq H deg` of the
partial factorization `H` with degree function `deg`. This is the quantity that Proposition 20.5.9
bounds, so that the source's "expected number of operations in `F` for the entire algorithm" is this
explicit datum rather than the bare product of the per-iteration *bound* with `E[L]`. It is a
`ℝ`-valued datum, linear in `E[L]` with the fixed per-iteration coefficient. -/
noncomputable def totalIterationCost (k lenq : ℕ) (H : Finset ℕ) (deg : ℕ → ℝ) (r : ℕ) : ℝ :=
  expectedLoopIters r * iterationCost k lenq H deg

/-- Proposition 20.5.9 (2) (source: "Combining this with the fact that `E[L] = O (len (r))`, it
follows that the expected number of operations in `F` for the entire algorithm is
`O (len (r) k ℓ² len (q))`"): with `totalIterationCost k lenq H deg` the concrete expected number
of operations in `F` for the entire algorithm, `E[L] = O (len (r))` (`loopLength_isBigO`) and the
per-iteration bound of clause (1) combine to give
`totalIterationCost =O[atTop] len (r) · k · (ℓ : ℝ)² · len (q)`. The growth variable is the factor
count `r`, and `len` is the repository bit-length owner `Nat.size`. This is the earlier
`len (r)`-order bound, not the sharper `O (k ℓ² len (q))` of Theorem 20.7. -/
theorem expectedTotalCost_isBigO_lenr (k : ℕ) (ℓ : ℕ) (lenq : ℕ) (H : Finset ℕ)
    (deg : ℕ → ℝ) (hdeg : ∀ h ∈ H, 0 ≤ deg h) (hℓ : totalDegree H deg = (ℓ : ℝ)) :
    (fun r : ℕ ↦ totalIterationCost k lenq H deg r) =O[Filter.atTop]
      (fun r : ℕ ↦ (Nat.size r : ℝ) * (k : ℝ) * (ℓ : ℝ) ^ 2 * (lenq : ℝ)) :=
  sorry

end EdFComplexity

public section
namespace EdFComplexity
/-- The actual logarithmic EDF bound on source arithmetic and random draws. -/
theorem Proposition_20_5_9_actual :
    ∃ (code : ANTLocal.Computation.RandomFieldRAM.Program) (C : ℕ), 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] [DecidableEq F], ringChar F=2 →
        ∀ (f : Polynomial F) (k : ℕ), ANTLocal.Ch20.EqualDegreeInput f k →
          ANTLocal.Computation.CountedRandomFieldRAM.LasVegasWithin code
            (ANTLocal.Computation.polynomialInput [k,Fintype.card F] [f])
            (ANTLocal.Ch20.EqualDegreeOutput f k)
            (C*Nat.size (f.natDegree/k)*k*f.natDegree^2*Nat.size (Fintype.card F))
            (C*(f.natDegree+1)^2) :=
  ANTLocal.Ch20.Proposition_20_5_6.logarithmic_iteration_factor_cost_counted
end EdFComplexity
end
