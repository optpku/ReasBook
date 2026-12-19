/-
Authors: Yankun Wang
-/

import UnitaryCoprimePairs_LiuLu_2026.Paper.SampleLaw
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Data.Fintype.BigOperators

open MeasureTheory ProbabilityTheory
namespace Paper

/-- The finite-average model is exactly the Bochner integral under the
canonical uniform probability law. This is a library bridge, not a new
assumption about the arithmetic statistics or their limiting distribution. -/
theorem average_eq_integral_sampleLaw (m n : ℕ) (hn : 0 < n)
    (f : Sample m n → ℝ) :
    average f = ∫ x, f x ∂(sampleLaw m n hn : Measure (Sample m n)) := by
  have hcard : Measure.count (Set.univ : Set (Sample m n)) = (n : ENNReal) ^ m := by
    simpa [Sample, Fintype.card_pi_const] using
      (Measure.count_apply_finset (Finset.univ : Finset (Sample m n)))
  change (∑ x, f x) / (n : ℝ) ^ m =
    ∫ x, f x ∂(uniformOn (Set.univ : Set (Sample m n)))
  rw [uniformOn, ProbabilityTheory.cond, Measure.restrict_univ,
    integral_smul_measure, integral_count, hcard]
  simp [div_eq_mul_inv, mul_comm]

/-- Closed proof of the integration bridge requested by the paper interface. -/
theorem finiteMeasureBridge : FiniteMeasureBridgeStatement :=
  average_eq_integral_sampleLaw

end Paper
