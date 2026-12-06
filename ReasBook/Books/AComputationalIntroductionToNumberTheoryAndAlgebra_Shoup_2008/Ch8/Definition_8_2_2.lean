/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Probability.ConditionalProbability

/-!
# `Definition 8.2.2`: the conditional probability of an event

For a discrete law `P` on a sample space `Ω` and an event `B` with `P[B] ≠ 0`, the probability
that an event `A` occurs, given the partial knowledge that `B` has occurred, is
`P[A | B] = ∑_{ω ∈ A} P(ω | B) = P[A ∩ B] / P[B]`. The conditional point masses `P(ω | B)` are
the point masses of mathlib's conditional measure `P.toMeasure[|B]`; the event value is recorded
in the shared owner as `PMF.condProb P A B hB`, with the two source equalities as atomic
companions.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

public section

universe u

variable {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]

/-- `Definition 8.2.2`. The conditional probability `P[A | B]` of an event `A` given an event `B`
of nonzero mass under the discrete law `P`, defined as the value of mathlib's conditional measure
`P.toMeasure[|B]` on `A`. The source side condition `P[B] ≠ 0` is the explicit hypothesis `hB`. -/
def condProb (P : PMF Ω) (A B : Set Ω) (hB : P.toMeasure B ≠ 0) : ENNReal :=
  PMF.condProb P A B hB

end

/-! `Definition 8.2.2`: the conditional probability of an event, its identification with the
value of mathlib's conditional measure, and the two source formulas — the sum over the outcomes
of `A` of the conditional point masses, and the ratio `P[A ∩ B] / P[B]`. -/
#check @ProbabilityTheory.PMF.condProb
#check @ProbabilityTheory.PMF.condProb_def
#check @ProbabilityTheory.PMF.condProb_eq_tsum_indicator
#check @ProbabilityTheory.PMF.condProb_eq_inv_mul_inter
