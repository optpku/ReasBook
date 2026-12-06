/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_4_2

/-!
# Exercise 8.4.6: the expectation bracket `[X]`

The item content is the bare notation `[X]` in §8.4 "Expectation and variance". The uploaded
source bundle contains no Exercise 8.4.6 statement, so no exercise claim can be reconstructed from
it. The only mathematics the item fixes is the expectation bracket itself, which is
Definition 8.4.1 (8.18): for a probability distribution `p` on a finite sample space `Ω` and
`X : Ω → ℝ`, `E[X] := ∑ ω, X ω * P(ω)`. That owner, its defining formula, and its
measure-theoretic bridge live in `Ch8.Definition_8_4_1` and are checked below rather than
redefined.
-/

open MeasureTheory ProbabilityTheory

open scoped BigOperators

/- Exercise 8.4.6: the bracket `[X]` is the expectation of (8.18), i.e. for a probability
distribution `p` on a finite sample space `Ω` and `X : Ω → ℝ`,
`PMF.expectation p X = ∑ ω, X ω * (p ω).toReal`, which is already owned by
`ProbabilityTheory.PMF.expectation`. -/
#check (ProbabilityTheory.PMF.expectation :
  {Ω : Type} → [Fintype Ω] → PMF Ω → (Ω → ℝ) → ℝ)
#check (ProbabilityTheory.PMF.expectation_def :
  {Ω : Type} → [Fintype Ω] → (p : PMF Ω) → (X : Ω → ℝ) →
    ProbabilityTheory.PMF.expectation p X = ∑ ω, X ω * (p ω).toReal)
#check (ProbabilityTheory.PMF.expectation_eq_integral :
  {Ω : Type} → [Fintype Ω] → [MeasurableSpace Ω] → [MeasurableSingletonClass Ω] →
    (p : PMF Ω) → (X : Ω → ℝ) →
    ProbabilityTheory.PMF.expectation p X = ∫ ω, X ω ∂p.toMeasure)

/-- The Job fragment `[X]` ends the inequality of printed Exercise 8.21. -/
public theorem source_expectation_product_bound {Ω : Type*} [Fintype Ω] (p : PMF Ω)
    (X Y : Ω → ℝ) (c : ℝ) (hX : ∀ ω, 0 ≤ X ω) (hY : ∀ ω, 0 ≤ Y ω ∧ Y ω ≤ c) :
    ProbabilityTheory.PMF.expectation p (fun ω ↦ X ω * Y ω) ≤
      c * ProbabilityTheory.PMF.expectation p X := by sorry
