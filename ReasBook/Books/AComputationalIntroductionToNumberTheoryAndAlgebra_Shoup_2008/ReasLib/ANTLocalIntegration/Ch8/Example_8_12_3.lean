/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_12_3_Geometric
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_12_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.SourceProbabilityImports

/-!
# Example 8.12.3: failure of interchanging expectation and series

On the geometric distribution on the positive integers with `P(j) = 2⁻ʲ`, the random variables
`X_i` of `geometricRandomVariable` satisfy `X_i(i) = 2^i`, `X_i(i + 1) = -2^(i+1)`, and
`X_i(j) = 0` otherwise. The Lean index is `i : ℕ` for the source index `i ≥ 1`, and the
positive-integer outcomes are `ℕ+`, with `X_i` supported at the outcomes `i + 1` and `i + 2`.

Every `X_i` has expectation `0`, so the series of expectations is `0`, while the pointwise series
`X = ∑_i X_i` equals `2` at the outcome `1` and `0` elsewhere, so `E[X] = 1`. This is the concrete
witness showing that Theorem 8.40 fails in general.
The data and its computation laws are owned by `Ch8/Remark_8_12_3_Geometric.lean`.
-/

open MeasureTheory

public section

/-- Example 8.12.3: on the geometric law `geometricLaw` with `P(j) = 2⁻ʲ`, the random variables
`geometricRandomVariable i` satisfy `E[X_i] = 0` for all `i`, hence `∑_i E[X_i] = 0`, while the
pointwise series `X = ∑_i X_i` has `E[X] = 1`. -/
theorem geometricExample_expectation_shift :
    (∀ i : ℕ,
        ∫ k, geometricRandomVariable i k ∂geometricLaw.toMeasure = 0) ∧
      (∑' i, ∫ k, geometricRandomVariable i k ∂geometricLaw.toMeasure = 0) ∧
        ∫ k, (∑' i, geometricRandomVariable i k) ∂geometricLaw.toMeasure = 1 := sorry

/-- Example 8.12.3, the pointwise series values: literally `X(1) = 2` and `X(j) = 0` for every
other positive integer `j`, where `X = ∑_i X_i` is the series of `geometricRandomVariable`. -/
theorem geometricExample_series_values (k : ℕ+) :
    (∑' i, geometricRandomVariable i k) = if k = 1 then 2 else 0 := sorry

end

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace ProbabilityTheory.PMF

variable {Ω : Type*} [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

/-- Variance is defined when the mean is finite. The expected square may be infinite. -/
def discreteExtendedVariance (p : PMF Ω) (X : Ω → ℝ) (_hX : p.HasFiniteExpectation X) :
    ℝ≥0∞ :=
  p.positiveIntegral (fun ω => (X ω - ∫ x, X x ∂p.toMeasure)^2)

theorem discreteVariance_of_finite_second_moment (p : PMF Ω) (X : Ω → ℝ)
    (hX : p.HasFiniteExpectation X) (h2 : p.HasFiniteExpectation (fun ω => (X ω)^2)) :
    (p.discreteExtendedVariance X hX).toReal =
      (∫ ω, (X ω)^2 ∂p.toMeasure) - (∫ ω, X ω ∂p.toMeasure)^2 ∧
      (∫ ω, X ω ∂p.toMeasure)^2 ≤ ∫ ω, (X ω)^2 ∂p.toMeasure := by sorry

theorem discreteVariance_affine (p : PMF Ω) (X : Ω → ℝ) (a b : ℝ)
    (hX : p.HasFiniteExpectation X) (h2 : p.HasFiniteExpectation (fun ω => (X ω)^2))
    (hAX : p.HasFiniteExpectation (fun ω => a * X ω + b)) :
    p.discreteExtendedVariance (fun ω => a * X ω + b) hAX =
      ENNReal.ofReal (a^2) * p.discreteExtendedVariance X hX := by sorry

theorem discreteVariance_sum_of_pairwise_independent {ι : Type*} [Fintype ι]
    (p : PMF Ω) (X : ι → Ω → ℝ)
    (hX : ∀ i, p.HasFiniteExpectation (X i))
    (h2 : ∀ i, p.HasFiniteExpectation (fun ω => (X i ω)^2))
    (hSum : p.HasFiniteExpectation (fun ω => ∑ i, X i ω))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) p.toMeasure) :
    p.discreteExtendedVariance (fun ω => ∑ i, X i ω) hSum =
      ∑ i, p.discreteExtendedVariance (X i) (hX i) := by sorry

/-- Equation (8.23) by grouping the conditional sample masses by the value of X. -/
theorem discreteConditionalExpectation_eq_image (p : PMF Ω) (X : Ω → ℝ)
    (B : Set Ω) (hB : p.toMeasure B ≠ 0) (hX : (p.condPMF B hB).ExistsExpectation X) :
    (p.condPMF B hB).extendedValue X =
      ((p.condPMF B hB).map X).extendedValue id := by sorry

/-- The countable law of total expectation. Each conditional mean is finite.
The weighted series is split into its positive and negative parts so the
unconditional mean may be either finite or one-sided infinite. -/
theorem discreteExtended_total_expectation {ι : Type*} [Countable ι]
    (p : PMF Ω) (X : Ω → ℝ) (B : ι → Set Ω)
    (hDisj : (Set.univ : Set ι).PairwiseDisjoint B)
    (hCover : ⋃ i, B i = Set.univ)
    (hX : p.ExistsExpectation X)
    (hCond : ∀ i (hi : p.toMeasure (B i) ≠ 0), (p.condPMF (B i) hi).HasFiniteExpectation X) :
    let I := {i : ι // p.toMeasure (B i) ≠ 0}
    let m := fun i : I => ∫ ω, X ω ∂(p.condPMF (B i.val) i.property).toMeasure
    p.extendedValue X =
      extendedValueFromParts
        (∑' i : I, ENNReal.ofReal (max (m i) 0) * p.toMeasure (B i.val))
        (∑' i : I, ENNReal.ofReal (max (-(m i)) 0) * p.toMeasure (B i.val)) := by sorry

end ProbabilityTheory.PMF
