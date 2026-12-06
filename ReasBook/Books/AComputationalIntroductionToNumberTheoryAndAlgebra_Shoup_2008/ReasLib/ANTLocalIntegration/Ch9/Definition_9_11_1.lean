/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.SourceNoisyFactored

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace AntStatements.Ch9

/-- True prime counts and composite occurrences are independent in RS. The
fresh tests on the composite occurrences are independent of the prime counts. -/
theorem noisy_rfn_first_error_independent_of_true_prime_product
    (m : ℕ) [NeZero m] (hm : 2 ≤ m) (test : SourcePrimalityTest)
    (t : ℕ) (ht : 1 ≤ t) (htm : t ≤ m) :
    let μ := (sourceNoisyRFNTrial m test).toMeasure
    let B := {o : SourceNoisyRFNInput m | (sourceRFNFactors o.1).prod = t}
    let B' := {o : SourceNoisyRFNInput m | (sourceNoisyRFNFactors o).prod = t}
    let G := {o : SourceNoisyRFNInput m | ¬ sourceNoisyRFNError o}
    B' ∩ G = B ∩ G ∧ IndepSet B G μ ∧
    μ.real (B' ∩ G) = (sourceGFactor m / t) * (1 - sourceRFNDelta m test) := by sorry

end AntStatements.Ch9
