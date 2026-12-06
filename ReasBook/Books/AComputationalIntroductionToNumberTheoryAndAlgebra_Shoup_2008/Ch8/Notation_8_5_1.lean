/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_5_2_SampleMean

/-!
# Notation 8.5.1 — the sample mean

In §8.5 (Some useful bounds), for a finite family `{X_i}_{i ∈ I}` of real-valued random
variables with `n := |I|`, the source sets

  `sampleMean X ω = (Fintype.card ι : ℝ)⁻¹ * ∑ i, X i ω`,

i.e. `X̄ := (1/n) Σ_{i ∈ I} X_i`, and calls `X` the *sample mean*. That definiens is already
owned by `sampleMean` in `Ch8/Definition_8_5_2_SampleMean.lean`; this item only identifies the
canonical owner, so it is a labeled `#check` block rather than a new alias.
-/

-- Notation 8.5.1: X̄ := (1/n) Σ_{i ∈ I} X_i, the sample mean of a finite family of
-- real-valued random variables, with `n := |I|`.
#check sampleMean
#check sampleMean_def
