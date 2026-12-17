/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.FiniteIntegration
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory
namespace Paper

/-- The finite arithmetic expectation is the expectation under the canonical
uniform sample law. This bridge introduces no new probabilistic assumption. -/
theorem expectation_eq_integral_sampleLaw (kind : PairKind) (l m n : ℕ) (hn : 0 < n) :
    expectation kind l m n =
      ∫ x, count kind l m n x ∂(sampleLaw m n hn : Measure (Sample m n)) :=
  average_eq_integral_sampleLaw m n hn (count kind l m n)

/-- The concrete finite-sample variance is Mathlib's probability variance.
The only measurability premise is automatic because the sample space is finite. -/
theorem variance_eq_probability_variance (kind : PairKind) (l m n : ℕ) (hn : 0 < n) :
    variance kind l m n =
      ProbabilityTheory.variance (count kind l m n)
        (sampleLaw m n hn : Measure (Sample m n)) := by
  calc
    variance kind l m n =
        ∫ x, (count kind l m n x - expectation kind l m n) ^ 2
          ∂(sampleLaw m n hn : Measure (Sample m n)) :=
      average_eq_integral_sampleLaw m n hn _
    _ = ∫ x, (count kind l m n x -
          ∫ y, count kind l m n y ∂(sampleLaw m n hn : Measure (Sample m n))) ^ 2
          ∂(sampleLaw m n hn : Measure (Sample m n)) := by
      rw [expectation_eq_integral_sampleLaw kind l m n hn]
    _ = ProbabilityTheory.variance (count kind l m n)
          (sampleLaw m n hn : Measure (Sample m n)) :=
      (ProbabilityTheory.variance_eq_integral
        (measurable_of_finite (count kind l m n)).aemeasurable).symm

/-- Pointwise agreement of the source normalized statistic with the usual
measure-theoretic expectation/variance formula. Positivity of the variance is
not needed for this identity; a CLT application must establish it separately. -/
theorem normalized_eq_probability_normalized (kind : PairKind) (l m n : ℕ)
    (hn : 0 < n) (x : Sample m n) :
    normalized kind l m n x =
      (count kind l m n x -
        ∫ y, count kind l m n y ∂(sampleLaw m n hn : Measure (Sample m n))) /
      Real.sqrt (ProbabilityTheory.variance (count kind l m n)
        (sampleLaw m n hn : Measure (Sample m n))) := by
  unfold normalized
  rw [expectation_eq_integral_sampleLaw kind l m n hn,
    variance_eq_probability_variance kind l m n hn]

end Paper
