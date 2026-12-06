/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_6

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_6_EDFBound

/-!
# Proposition 20.5.12: the tightened expected running-time estimates for Algorithm EDF

Statement entry for the pipeline item labeled `Proposition 20.5.12` (Shoup, *A Computational
Introduction to Number Theory and Algebra*, §20.4.2 "Factoring polynomials: the Cantor–Zassenhaus
algorithm"). The passage follows the proof of Theorem 20.7: on input `f, k`, with `f ∈ F[X]` monic
of degree `ℓ > 0` a product of `r := ℓ / k` distinct monic irreducibles each of degree `k`, and in
the case `p = 2`, it records two expected-running-time estimates that improve on the quick-and-dirty
bound of Remark 20.5.6 while still falling short of Theorem 20.7's `O (k ℓ² len (q))`:

* the cost of each iteration of the main loop is `O (k ℓ² len (q))` operations in `F`;
* combined with `E[L] = O (len (r))`, where `L` is the number of iterations of the main loop, the
  expected number of operations in `F` for the entire algorithm is
  `O (len (r) k ℓ² len (q))`.

The concrete cost data (`iterationCost`, `totalDegree`, the deterministic `iterationCost_le`, and
the partial-factorization identity `totalDegree_eq`) live in the reusable foundation
`Ch20.Remark_20_5_6_EDFBound`; the random loop length `L` behind `E[L] = O (len (r))` lives in
`Ch20.Exercise_20_5_3_StepCount`. The two clauses are stated here against `Asymptotics.IsBigO` at
`Filter.atTop`, the chapter's convention for running-time estimates, with `len r` read through the
repository's `Nat.size` bit-length owner.
-/

open Filter Asymptotics

public section

namespace EdFComplexity

/-- Proposition 20.5.12 (1) (source: "the cost of each iteration of the main loop is
`O (k ℓ² len (q))` operations in `F`"): the per-main-loop-iteration operation count
`iterationCost k lenq H deg = k · len (q) · Σ_{h ∈ H} deg (h)²` of Algorithm EDF is `=O[atTop]` of
`k · ℓ² · len (q)` as the field-size logarithm `lenq → ∞`. The two sides are the concrete cost
function `lenq ↦ iterationCost k lenq H deg` and its bound `lenq ↦ k * ℓ^2 * lenq`, so this is the
asymptotic form of the deterministic `iterationCost_le`, obtained from the source's step
`Σ_{h ∈ H} deg (h)² ≤ (Σ_{h ∈ H} deg h)² = ℓ²` (the `deg h ≥ 0` and `Σ_{h ∈ H} deg h = ℓ`
hypotheses are those of `iterationCost_le`). -/
theorem iterationCost_isBigO (k : ℕ) (H : Finset ℕ) (deg : ℕ → ℝ) (ℓ : ℝ)
    (hdeg : ∀ h ∈ H, 0 ≤ deg h) (hℓ : totalDegree H deg = ℓ) :
    (fun lenq : ℕ ↦ iterationCost k lenq H deg) =O[Filter.atTop]
      (fun lenq : ℕ ↦ (k : ℝ) * ℓ ^ 2 * (lenq : ℝ)) :=
  sorry

/-- Proposition 20.5.12 (2) (source: "Combining this with the fact that `E[L] = O (len (r))`, it
follows that the expected number of operations in `F` for the entire algorithm is
`O (len (r) k ℓ² len (q))`"): with `expectedIters r` the loop length expectation `E[L]` and
`totalExpectedCost r` the total expected number of operations in `F` as functions of the number
`r := ℓ / k` of distinct irreducible factors, if `E[L] = O (len (r))` and
`totalExpectedCost = O (E[L] · k ℓ² len (q))` — the per-iteration bound of clause (1) multiplied by
the expected iteration count — then the expected number of operations in `F` for the entire
algorithm is `=O[atTop]` of `len (r) · k · ℓ² · len (q)`. Here `len` is the repository bit-length
owner `Nat.size`, and the growth variable is the factor count `r`. -/
theorem total_cost_isBigO_lenr (totalExpectedCost expectedIters : ℕ → ℝ) (k : ℕ) (ℓ : ℝ)
    (lenq : ℕ)
    (hIters : expectedIters =O[Filter.atTop] fun r : ℕ ↦ (Nat.size r : ℝ))
    (hcost : totalExpectedCost =O[Filter.atTop]
      fun r : ℕ ↦ expectedIters r * ((k : ℝ) * ℓ ^ 2 * (lenq : ℝ))) :
    totalExpectedCost =O[Filter.atTop]
      fun r : ℕ ↦ (Nat.size r : ℝ) * (k : ℝ) * ℓ ^ 2 * (lenq : ℝ) :=
  sorry

end EdFComplexity

public section
namespace EdFComplexity
theorem proposition_20_5_12_actual :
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
