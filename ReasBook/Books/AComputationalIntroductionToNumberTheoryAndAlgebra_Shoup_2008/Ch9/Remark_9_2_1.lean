/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Remark_9_2_1_HaltsAlmostSurely

/-!
# Remark 9.2.1: the standing scope of halting with probability 1

Having defined in §9.1, for an algorithm `A` on input `x`, the halting probability
`α = ∑_{ω ∈ Ω} 2^{-|ω|}` over exact execution paths and, when `α = 1`, the associated
distribution `P` with `P ω = 2^{-|ω|}`, Remark 9.2.1 announces the scope of the rest of the
chapter: the authors "shall mainly be interested in algorithms that halt with probability 1 on
all inputs", pointing forward to four examples that supply simple sufficient criteria.

The reusable mathematical content is the halting-with-probability-one predicate and its "on all
inputs" family form, owned by the directly importable foundation module
`Ch9.Remark_9_2_1_HaltsAlmostSurely` (namespace `ProbabilisticAlgorithm`). This file keeps the
labeled source-facing entry and records the canonical measure-theory anchors
`MeasureTheory.ae_iff_prob_eq_one` and `MeasureTheory.mem_ae_iff_prob_eq_one`. The forward
pointer to the four criteria is a reference to sibling items, not a mathematical assertion, so
it is recorded here in prose only.
-/

open MeasureTheory

@[expose] public section

/- Remark 9.2.1: the source has just defined, for an algorithm `A` on input `x`, the halting
probability `α = ∑_{ω ∈ Ω} 2^{-|ω|}` and, when `α = 1`, the associated distribution
`P ω = 2^{-|ω|}`; the chapter then restricts attention to algorithms that halt with probability 1
on all inputs. In Lean these are the foundation owners
`ProbabilisticAlgorithm.HaltsWithProbabilityOne P halt`, meaning `P halt = 1` for the halting
event `halt` of one execution, and the pointwise family form
`ProbabilisticAlgorithm.HaltsWithProbabilityOneOnAllInputs P halt`, meaning `∀ x, P x (halt x) = 1`.
The forward pointer to the four criteria (Examples 9.1–9.4) is not a mathematical assertion and is
recorded in prose only. -/
#check @ProbabilisticAlgorithm.HaltsWithProbabilityOne
#check @ProbabilisticAlgorithm.HaltsWithProbabilityOneOnAllInputs

section CanonicalReuse

#check @MeasureTheory.ae_iff_prob_eq_one
#check @MeasureTheory.mem_ae_iff_prob_eq_one
#check @ProbabilisticAlgorithm.haltsWithProbabilityOne_iff_ae
#check @ProbabilisticAlgorithm.haltsWithProbabilityOne_iff_mem_ae

end CanonicalReuse

end
