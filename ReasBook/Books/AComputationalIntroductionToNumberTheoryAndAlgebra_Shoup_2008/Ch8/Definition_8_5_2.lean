/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.StrongLaw
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_5_2_SampleMean
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_5_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_5_1

/-!
Definition 8.5.2. This fact, known as the law of large numbers, justifies the usual intuitive
interpretation given to expectation.

This item only names the finite-sample fact (8.25) established in `Ch8.Proposition_8_5_1` and its
high-probability consequence (8.26) established in `Ch8.Remark_8_5_3`; the source sentence itself
introduces no new object or theorem. The abstract almost-everywhere form of the law of large
numbers is the stronger, differently layered mathlib theorem `ProbabilityTheory.strong_law_ae_real`
(reuse only; it does not state the finite-`n` bound). The reusable sample mean and the standing
family hypothesis `IsSampleMeanFamily` live in `Ch8.Definition_8_5_2_SampleMean`.

-/

#check @meas_sampleMean_sub_mean_ge_le
#check @law_of_large_numbers_high_probability
#check @sampleMean
#check @sampleMean_def
#check @IsSampleMeanFamily
#check @ProbabilityTheory.strong_law_ae_real
#check @ProbabilityTheory.variance_sum
#check @MeasureTheory.Measure.real
#check @MeasureTheory.mul_meas_ge_le_lintegral
