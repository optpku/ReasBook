/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.List.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Halting strings `0^n 1` of Example 9.2.1

The sample space of the motivating example is the set of bit strings consisting of zero or more
`0` bits followed by a single `1` bit. This module owns the concrete encoding
`haltingString n = 0^n 1 : List Bool`, its shape/injectivity/length API, and the explicit
probability mass function on `ℕ` assigning to the index `n` the mass `2^{-(n+1)} = 2^{-|0^n 1|}`.
-/

open MeasureTheory
open scoped ENNReal

@[expose] public section

namespace ProbabilisticAlgorithm

/-- The halting bit string with `n` leading zero bits followed by a single `1` bit, i.e. the
source's `ω = 0^n 1` as a list of bits. -/
def haltingString (n : ℕ) : List Bool := List.replicate n false ++ [true]

/-- Shape characterization of the halting strings: `w` is `0^n 1` exactly when `w` has length
`n + 1`, ends in `true`, and its first `n` entries are all `false`. -/
theorem haltingString_iff (w : List Bool) (n : ℕ) :
    w = haltingString n ↔
      w.length = n + 1 ∧ w.getLast? = some true ∧ w.take n = List.replicate n false :=
  sorry

/-- Distinct numbers of leading zeros yield distinct halting strings. -/
theorem haltingString_injective : Function.Injective haltingString :=
  sorry

/-- The length of the halting string `0^n 1` is `n + 1`; this is the source's `|ω|`. -/
theorem haltingString_length (n : ℕ) : (haltingString n).length = n + 1 :=
  sorry

/-- The point mass `2^{-|ω|}` attached to `n` leading zeros, where `|ω| = n + 1`, as an extended
nonnegative real weight. -/
noncomputable def haltingWeight (n : ℕ) : ℝ≥0∞ := (2 : ℝ≥0∞) ^ (-((n + 1 : ℤ)))

/-- The point mass `2^{-(n+1)}` as a nonnegative real coefficient. -/
noncomputable def haltingWeightNN (n : ℕ) : NNReal := (2 : NNReal) ^ (-((n + 1 : ℤ)))

/-- The halting weight of a halting string in terms of the source's `|ω|`. -/
theorem haltingString_weight (n : ℕ) :
    haltingWeight n = (2 : ℝ≥0∞) ^ (-(((haltingString n).length : ℤ))) :=
  sorry

/-- The normalization of the halting weights in nonnegative real form, used to assemble the PMF. -/
theorem haltingWeightNN_hasSum_one : HasSum haltingWeightNN 1 :=
  sorry

/-- The PMF carrier: the concrete coefficients `2^{-(n+1)}`, whose sole proof component is the
has-sum normalization. -/
noncomputable def haltingCoefficientFunction : ℕ → ℝ≥0∞ := fun n ↦ (haltingWeightNN n : ℝ≥0∞)

/-- The normalization of the concrete PMF coefficients. -/
theorem haltingCoefficientFunction_hasSum : HasSum haltingCoefficientFunction 1 :=
  ENNReal.hasSum_coe.2 haltingWeightNN_hasSum_one

/-- The explicit PMF underlying the halting experiment, with all coefficients `2^{-(n+1)}` and
only the `HasSum` normalization proof deferred. -/
noncomputable def haltingWeightPMF : PMF ℕ :=
  ⟨haltingCoefficientFunction, haltingCoefficientFunction_hasSum⟩


/-- The weights `2^{-(n+1)}` sum to one, so the halting experiment halts with probability one. -/
theorem haltingWeight_tsum : ∑' n : ℕ, haltingWeight n = 1 :=
  sorry

/-- The extended-nonnegative mass at `n` is the halting weight `2^{-(n+1)}`. -/
theorem haltingWeight_coe_NN (n : ℕ) : haltingWeight n = (haltingWeightNN n : ℝ≥0∞) :=
  sorry

/-- Point-mass normal form: the PMF mass at `n` is the halting weight `2^{-(n+1)}`. -/
theorem haltingWeightPMF_apply (n : ℕ) :
    (haltingWeightPMF n : ℝ≥0∞) = haltingWeight n :=
  sorry

/-- The PMF normalization: total mass one. -/
theorem haltingWeightPMF_tsum : ∑' n : ℕ, (haltingWeightPMF n : ℝ≥0∞) = 1 :=
  sorry

/-- The probability measure on `ℕ` attached to the halting weights. -/
noncomputable def haltingMeasure : Measure ℕ := haltingWeightPMF.toMeasure

/-- The measure is a probability measure, the source's normalization of the halting experiment. -/
instance haltingMeasure_isProbabilityMeasure : IsProbabilityMeasure haltingMeasure :=
  PMF.toMeasure.isProbabilityMeasure haltingWeightPMF

/-- Measure-level point mass: each index `n` carries the mass `2^{-(n+1)}`. -/
theorem haltingMeasure_singleton (n : ℕ) : haltingMeasure {n} = haltingWeight n :=
  sorry

end ProbabilisticAlgorithm

end
