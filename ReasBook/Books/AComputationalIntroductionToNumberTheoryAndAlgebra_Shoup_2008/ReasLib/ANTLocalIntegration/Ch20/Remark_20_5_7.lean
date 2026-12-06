/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Remark_20_5_6_EDFBound

/-!
# Remark 20.5.7: the degree sum-of-squares bound in the EDF cost analysis

Source entry for the pipeline item labeled `Remark 20.5.7` (Shoup, *A Computational Introduction
to Number Theory and Algebra*, §20.4.2 "Factoring polynomials: the Cantor–Zassenhaus algorithm").
For a finite set `H` of partial factors with nonnegative degrees `deg h` and total degree
`∑ h ∈ H, deg h = ℓ`, the display
`k · len (q) · Σ_{h ∈ H} deg (h)^2 ≤ k · len (q) · (Σ_{h ∈ H} deg h)^2 = k · ℓ^2 · len (q)`
records the per-iteration bound, stated here with the existing owners
`EdFComplexity.iterationCost` and `EdFComplexity.totalDegree`. The underlying inequality
`Σ_{h ∈ H} deg (h)^2 ≤ (Σ_{h ∈ H} deg h)^2` is the existing theorem
`EdFComplexity.sum_deg_sq_le_sq_sum_deg`. The identity `∑ h ∈ H, deg h = ℓ` is supplied as an
explicit hypothesis where needed. The remark introduces no new objects; its two displayed
steps are the atomic theorems below. The statement does not require `H` to be nonempty.
-/

public section

namespace EdFComplexity

open scoped BigOperators

/-- Remark 20.5.7 (1): with nonnegative degrees `deg h` for `h ∈ H`, the per-iteration EDF cost
`iterationCost k lenq H deg = k · len (q) · ∑ h ∈ H, deg (h)^2` is at most the middle expression
`k · len (q) · (totalDegree H deg)^2`, i.e.
`k · len (q) · Σ_{h ∈ H} deg (h)^2 ≤ k · len (q) · (Σ_{h ∈ H} deg h)^2`. -/
theorem iterationCost_le_sq_display (k lenq : ℕ) (H : Finset ℕ) (deg : ℕ → ℝ)
    (hdeg : ∀ h ∈ H, 0 ≤ deg h) :
    iterationCost k lenq H deg ≤ (k : ℝ) * (lenq : ℝ) * (totalDegree H deg) ^ 2 :=
  sorry

/-- Remark 20.5.7 (2): given the total degree identity `totalDegree H deg = ℓ`, the middle
expression equals the final bound `k · ℓ^2 · len (q)`, i.e.
`k · len (q) · (Σ_{h ∈ H} deg h)^2 = k · ℓ^2 · len (q)`. -/
theorem iterationCost_eq_degree_sq (k lenq : ℕ) (H : Finset ℕ) (deg : ℕ → ℝ) (ℓ : ℝ)
    (hℓ : totalDegree H deg = ℓ) :
    (k : ℝ) * (lenq : ℝ) * (totalDegree H deg) ^ 2 = (k : ℝ) * (lenq : ℝ) * ℓ ^ 2 :=
  sorry

end EdFComplexity

end
