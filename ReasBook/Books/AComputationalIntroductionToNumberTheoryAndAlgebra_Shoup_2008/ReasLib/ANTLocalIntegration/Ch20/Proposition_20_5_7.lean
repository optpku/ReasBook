/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_6
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_7_LoopLength
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Proposition_20_5_12

/-!
# Proposition 20.5.7: the `E[L]`-driven expected running time of Algorithm EDF

Statement entry for the pipeline item labeled `Proposition 20.5.7` (Shoup, *A Computational
Introduction to Number Theory and Algebra*, §20.4.2 "Factoring polynomials: the Cantor–Zassenhaus
algorithm"). The locatable passage is the paragraph immediately above Theorem 20.7, after the proof
of the claim `E[L] = O (len (r))`. On input `f, k`, with `f ∈ F[X]` monic of degree `ℓ > 0` a
product of `r := ℓ / k` distinct monic irreducibles each of degree `k`, and in the case `p = 2`, it
combines the per-iteration cost with the expected loop length:

* the cost of each iteration of the main loop is `O (k ℓ² len (q))` operations in `F`;
* combining this with `E[L] = O (len (r))`, the expected number of operations in `F` for the
  entire algorithm is `O (len (r) k ℓ² len (q))`;

this improves on the quick-and-dirty estimate of Remark 20.5.6, though it falls short of
Theorem 20.7's `O (k ℓ² len (q))` (the `r`-factor `e^{len (r)} = q` is still present).

Clause (1) is the shared per-iteration bound already owned by
`EdFComplexity.iterationCost_isBigO`; it is consumed here rather than re-declared. This passage's
own contribution is clause (2), the `E[L]`-driven combination stated for the abstract expected
iteration count `expectedIters` (the actual `E[L]`) and the total expected cost, resting on the
reusable foundation `Ch20.Proposition_20_5_7_LoopLength` (`expectedLoopIters`, `loopLength_isBigO`,
the concrete stand-in for `E[L]`) and the deterministic cost data `iterationCost` of
`Ch20.Remark_20_5_6_EDFBound` (as re-exported by `Ch20.Proposition_20_5_12`). The estimates are
stated against `Asymptotics.IsBigO` at `Filter.atTop`, the chapter's convention for running-time
estimates, with `len` read through the repository's `Nat.size` bit-length owner.
-/

open Filter Asymptotics

public section

namespace EdFComplexity

/- Proposition 20.5.7

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 552.



(1) The per-iteration cost is `=O[atTop]` of `k · ℓ² · len (q)` as `lenq → ∞`, i.e.
`fun lenq ↦ iterationCost k lenq H deg =O[atTop] fun lenq ↦ k * ℓ ^ 2 * lenq`.

(2) Combining this with `E[L] = O (len (r))`, where `E[L]` is the expected loop length
`expectedIters` as a function of the factor count `r := ℓ / k`, and where the total expected cost
satisfies `totalExpectedCost =O[atTop] fun r ↦ expectedIters r * (k * ℓ ^ 2 * lenq)`, it follows
that the expected number of operations in `F` for the entire algorithm is
`=O[atTop] fun r ↦ len (r) * k * ℓ ^ 2 * lenq`. This is the `E[L]`-driven combination bound
`EdFComplexity.total_cost_isBigO_lenr`, with `len` read through `Nat.size`. -/
#check @EdFComplexity.iterationCost_isBigO

#check (EdFComplexity.total_cost_isBigO_lenr : ∀ (totalExpectedCost expectedIters : ℕ → ℝ) (k : ℕ) (ℓ : ℝ) (lenq : ℕ), expectedIters =O[Filter.atTop] (fun r : ℕ ↦ (Nat.size r : ℝ)) → totalExpectedCost =O[Filter.atTop] (fun r : ℕ ↦ expectedIters r * ((k : ℝ) * ℓ ^ 2 * (lenq : ℝ))) → totalExpectedCost =O[Filter.atTop] (fun r : ℕ ↦ (Nat.size r : ℝ) * (k : ℝ) * ℓ ^ 2 * (lenq : ℝ)))

end EdFComplexity

public section
namespace EdFComplexity
/-- The actual logarithmic EDF bound on source arithmetic and random draws. -/
theorem Proposition_20_5_7_actual :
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
