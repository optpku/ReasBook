/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Proposition 8.1.3: elementary probabilities of `∅`, `Ω`, and complements

The elementary facts `P[∅] = 0`, `P[Ω] = 1`, and `P[Ā] = 1 - P[A]` are all immediate
consequences of the probability-measure axioms, and mathlib owns each of them verbatim. Following
Remark 8.1.2, an event `A` is a subset `A : Set Ω` of the sample space and the probability of `A`
is the real value `μ.real A` of a probability measure `μ : Measure Ω` carrying
`MeasureTheory.IsProbabilityMeasure μ`.

The labeled entries below restate these facts in the textbook's function-level `P[A]` phrasing by
checking the canonical mathlib owners directly at the source's own generality.
-/

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [MeasureTheory.IsProbabilityMeasure μ]
  {A : Set Ω}

/-
Proposition 8.1.3 (1). The probability of the empty event `∅` is `0`. This is
`MeasureTheory.measureReal_empty`, which holds for any measure `μ` with no probability hypothesis;
it is checked below at that generality.
-/
#check (MeasureTheory.measureReal_empty (μ := μ) : μ.real (∅ : Set Ω) = 0)

/-
Proposition 8.1.3 (2). The probability of the whole sample space `Ω` is `1`. The canonical owner
is `MeasureTheory.probReal_univ`, which requires `MeasureTheory.IsProbabilityMeasure μ`;
`MeasureTheory.measureReal_univ_eq_one` is only its deprecated alias.
-/
#check (MeasureTheory.probReal_univ (μ := μ) : μ.real (Set.univ : Set Ω) = 1)

/-
Proposition 8.1.3 (3). For every event `A` with `MeasurableSet A`, the probability of the
complementary event `Ā` satisfies `P[Ā] = 1 - P[A]`. This is
`MeasureTheory.probReal_compl_eq_one_sub`, the exact owner with the same measurability side
condition. The variants `MeasureTheory.probReal_compl_eq_one_sub₀`,
`MeasureTheory.probReal_add_probReal_compl`, `MeasureTheory.prob_add_prob_compl`, and
`MeasureTheory.IsProbabilityMeasure.measure_univ` are related but distinct.
-/
#check (MeasureTheory.probReal_compl_eq_one_sub (μ := μ) (s := A) :
  MeasurableSet A → μ.real Aᶜ = 1 - μ.real A)
