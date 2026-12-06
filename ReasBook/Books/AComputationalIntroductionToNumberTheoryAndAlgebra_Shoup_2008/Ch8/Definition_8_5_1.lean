/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_5_2_SampleMean

/-!
# Definition 8.5.1: the sample mean

Definition 8.5.1. In the standing setup of a finite, non-empty family
`{X_i}_{i ∈ I}` of real-valued random variables with `n := |I|`, the variable
`X := (1/n) Σ_{i ∈ I} X_i` is called the sample mean of `{X_i}_{i ∈ I}`.

This notion already has a canonical project owner, `sampleMean`, defined for any
finite index type by `sampleMean X ω = (Fintype.card ι)⁻¹ * ∑ i, X i ω`; the
defining equation is recorded by `sampleMean_def`. The textbook label merely
names that owner, so no new declaration (and, in particular, no alias) is
introduced here.
-/

#check @sampleMean
#check @sampleMean_def
