/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_3_Trial

/-!
# Example 8.1.3: Bernoulli trials and the coin toss

A *Bernoulli trial* is an experiment with only two possible outcomes: success, occurring with
probability `p`, and failure, occurring with probability `q := 1 - p`. The names "success" and
"failure" are arbitrary and may be relabelled; a coin toss is the basic instance, where success is
associated with the coin coming up heads and a fair coin has `p = q = 1 / 2`.

The canonical owner of this notion in Mathlib is `ProbabilityTheory.bernoulliMeasure`, which places
mass `p` at a chosen point `x : X` and mass `σ p` at a second point `y : X`; it is already a
probability measure, and its masses on arbitrary measurable sets and its pushforwards are recorded
by the companion API checked at the end of the file. The reusable point-mass bridges on distinct
outcomes live in `Ch8.Example_8_1_3_Trial`; this file keeps the source-facing entries of the example
together with the coin-toss specializations.
-/

universe u

open MeasureTheory ProbabilityTheory

public section

namespace BernoulliTrial

/-- The success outcome of a coin toss: heads is the outcome the source associates with success in
a Bernoulli trial. -/
abbrev heads : Bool := true

/-- The failure outcome of a coin toss: tails is the outcome the source associates with failure in
a Bernoulli trial. -/
abbrev tails : Bool := false

/-- The fair success probability `1 / 2`, as an element of the unit interval; for a fair coin the
failure probability `σ (1 / 2)` is again `1 / 2`. -/
noncomputable def fairCoinProb : unitInterval := ⟨1 / 2, by norm_num⟩

/-- The distribution of a coin toss whose success probability is `p`: the Bernoulli trial on the
outcomes heads and tails, expressed as the canonical measure `bernoulliMeasure`. -/
noncomputable def coinTrial (p : unitInterval) : Measure Bool := bernoulliMeasure heads tails p

/-- `Example 8.1.3 (1)`. A Bernoulli trial is an experiment with only two possible outcomes,
success with probability `p` and failure with probability `q := 1 - p`, modelled by
`coinTrial p = bernoulliMeasure heads tails p`. Success is associated with the coin coming up
heads, so the outcome heads carries mass `p`. The general distinct-outcome version of this mass is
`ProbabilityTheory.bernoulliMeasure_singleton_success`, and the canonical owner of the trial is
`ProbabilityTheory.bernoulliMeasure`. -/
theorem coinTrial_mass_heads (p : unitInterval) :
    coinTrial p {heads} = (unitInterval.toNNReal p : ENNReal) := sorry

/-- `Example 8.1.3 (2)`. In the Bernoulli trial `coinTrial p = bernoulliMeasure heads tails p`,
failure is associated with tails, so the outcome tails carries mass `q := 1 - p`, i.e. `σ p`. The
general distinct-outcome version of this mass is
`ProbabilityTheory.bernoulliMeasure_singleton_failure`. -/
theorem coinTrial_mass_tails (p : unitInterval) :
    coinTrial p {tails} = (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) := sorry

/-- `Example 8.1.3 (3)`. Success and failure are arbitrary names that may be relabelled: for a map
`f : Bool → Y` with `f heads ≠ f tails`, pushing `coinTrial p` forward sends the success mass `p`
to the renamed success outcome `f heads`. The convention that heads is success is preserved. -/
theorem coinTrial_relabel_success {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (f : Bool → Y) (hxy : f heads ≠ f tails) (p : unitInterval) :
    (coinTrial p).map f {f heads} = (unitInterval.toNNReal p : ENNReal) := sorry

/-- `Example 8.1.3 (4)`. For a relabelling `f : Bool → Y` with `f heads ≠ f tails`, the failure
mass `q := 1 - p` of `coinTrial p` moves to the renamed failure outcome `f tails`. -/
theorem coinTrial_relabel_failure {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (f : Bool → Y) (hxy : f heads ≠ f tails) (p : unitInterval) :
    (coinTrial p).map f {f tails} = (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) := sorry

/-- `Example 8.1.3 (5)`. The full pushforward law for relabelled trials: `(coinTrial p).map f` is
the weighted sum `p • dirac (f heads) + σ p • dirac (f tails)`, i.e. the mass `p` stays on the
image of the success outcome and `σ p` on the image of the failure outcome. -/
theorem coinTrial_relabel_law {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (f : Bool → Y) (hxy : f heads ≠ f tails) (p : unitInterval) :
    (coinTrial p).map f =
      (unitInterval.toNNReal p : ENNReal) • MeasureTheory.Measure.dirac (f heads) +
        (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) •
          MeasureTheory.Measure.dirac (f tails) := by
  rw [coinTrial, map_bernoulliMeasure, bernoulliMeasure_def]
  rfl

/-- For the fair coin, `p = q = 1/2`: the success outcome heads carries mass `1/2`. -/
theorem fairCoin_mass_heads : coinTrial fairCoinProb {heads} = (1 / 2 : ENNReal) := sorry

/-- For the fair coin, `p = q = 1/2`: the failure outcome tails carries mass `1/2`. -/
theorem fairCoin_mass_tails : coinTrial fairCoinProb {tails} = (1 / 2 : ENNReal) := sorry

/-- The coin is fair, `p = 1/2`, exactly when its success mass `p` equals its failure mass
`q := 1 - p`; a biased coin has `p ≠ 1/2`, so the two masses are unequal. -/
theorem fairCoin_iff_success_mass_eq_failure_mass (p : unitInterval) :
    p = fairCoinProb ↔
      (unitInterval.toNNReal p : ENNReal) =
        (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) := sorry

end BernoulliTrial

/-
`Example 8.1.3 (canonical reuse)`. Mathlib's canonical owner of the two-outcome experiment is
`ProbabilityTheory.bernoulliMeasure x y p`, which places mass `p` at `x` and mass `σ p` at `y`; it
is already a probability measure, and its masses on arbitrary measurable sets (and their
pushforwards) are recorded by the companion API checked below. The point-mass bridges
`bernoulliMeasure_singleton_success` and `bernoulliMeasure_singleton_failure` live in
`Ch8.Example_8_1_3_Trial`.
-/
#check @bernoulliMeasure
#check @bernoulliMeasure_apply
#check @bernoulliMeasure_real_apply
#check @instIsProbabilityMeasureBernoulliMeasure
#check @map_bernoulliMeasure
#check @bernoulliMeasure_singleton_success
#check @bernoulliMeasure_singleton_failure

end
