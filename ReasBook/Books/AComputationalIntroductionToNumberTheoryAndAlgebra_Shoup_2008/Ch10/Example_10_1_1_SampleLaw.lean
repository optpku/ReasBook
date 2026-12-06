/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Remark_10_1_4_Test
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Constructions.Pi
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Exercise_9_13_3_MonteCarlo

/-!
# The uniform `k`-round sample law on `Zₙ⁺` (source Example 10.1.1)

Both primality tests of the example draw the `k` rounds `α₁, …, α_k` independently and uniformly
from the non-zero residues `Zₙ⁺ = Ch10.millerRabinNonzero n`. This module owns that concrete
sampling law as the product of the counting measures on the finite type
`{a : ZMod n // a ≠ 0}`, normalized to total mass `1`, together with its exact count formula, its
total mass, and its
identification with the product law of `Ch10.oneSidedChanceMap` used by the §10.2 template
`Ch10.OneSidedPrimalityTest`.

Statements only; deferred proof bodies are exactly `:= sorry`.
-/

open MeasureTheory

public section

namespace Ch10

/-- The total counting mass of the sample space: the product over `Fin k` of the cardinality of
`Zₙ⁺`, i.e. `(n - 1) ^ k`. -/
noncomputable def eulerSampleTotal (n k : ℕ) : ENNReal :=
  ∏ _ : Fin k, (Nat.card {a : ZMod n // a ≠ 0} : ENNReal)

/-- The uniform sample law of `k` independent draws from `Zₙ⁺`: the product over `Fin k` of the
counting measure on the finite type `{a : ZMod n // a ≠ 0}` of non-zero residues, normalized by
the total counting mass `Ch10.eulerSampleTotal`. On a finite sample space this is the uniform
probability law, so the probability of an event `s` is exactly `Nat.card s / Nat.card (Fin k → Zₙ⁺)`;
the template law `T.sampleLaw k` of `Ch10.OneSidedPrimalityTest` is identified with it by
`eulerSampleLaw_eq_sampleLaw`. -/
noncomputable abbrev eulerSampleLaw (n k : ℕ) : Measure (Fin k → {a : ZMod n // a ≠ 0}) :=
  (eulerSampleTotal n k)⁻¹ •
    MeasureTheory.Measure.pi fun _ : Fin k => MeasureTheory.Measure.count

/-- The uniform sample law is a probability measure: its total mass is one. In the source range
`2 ≤ n` the sample space `Zₙ⁺` is nonempty, and for `k = 0` there is a single empty tuple. -/
theorem eulerSampleLaw_isProbabilityMeasure (n k : ℕ) (hne : 2 ≤ n) :
    IsProbabilityMeasure (eulerSampleLaw n k) :=
  sorry

/-- Count formula for the sample law: the `eulerSampleLaw n k`-measure of a set `s` of `k`-tuples
of non-zero residues is `|s| / |Fin k → Zₙ⁺|`, the exact uniform rational probability. -/
theorem eulerSampleLaw_apply (n k : ℕ)
    (s : Set (Fin k → {a : ZMod n // a ≠ 0})) :
    eulerSampleLaw n k s = (Nat.card s : ENNReal) / (Nat.card (Fin k → {a : ZMod n // a ≠ 0})) :=
  sorry

/-- The sample law is a probability measure on the non-empty sample space `Fin k → Zₙ⁺` (for
`n ≥ 2`), so its total mass is `1`. -/
theorem eulerSampleLaw_univ (n k : ℕ) (hne : 2 ≤ n) :
    eulerSampleLaw n k Set.univ = 1 :=
  sorry

/-- Uniform-sampling bridge: for `n ≥ 2` the product counting law is the product of the §10.2
template's uniform law `Ch10.oneSidedChanceMap`, i.e. the sampling law `T.sampleLaw k` of any
`Ch10.OneSidedPrimalityTest` on input `n` is exactly `eulerSampleLaw n k`. -/
theorem eulerSampleLaw_eq_sampleLaw (n k : ℕ) (hne : 2 ≤ n) {c : ℝ}
    (T : OneSidedPrimalityTest n c) [NeZero n] :
    T.sampleLaw k hne = eulerSampleLaw n k :=
  sorry

/-- Normalization of the sample space: `|Fin k → Zₙ⁺| = (n - 1) ^ k`, using `|Zₙ⁺| = n - 1`
(Definition 10.1.1). -/
theorem card_sampleType (n k : ℕ) :
    Nat.card (Fin k → {a : ZMod n // a ≠ 0}) = (n - 1) ^ k :=
  sorry

end Ch10
