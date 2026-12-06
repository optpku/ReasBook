/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Remark_9_2_1_HaltsAlmostSurely

/-!
# Proposition 9.2.1

The source entry "Proposition 9.2.1" (§9.1.2) is a methodological remark rather than a new
mathematical statement: after the rigorous definitional framework for probabilistic algorithms
of §9.1.1, the authors reason "at a higher, and more intuitive, level", leaving the translation
of their arguments into the framework to the reader, and they announce the standing convention
that "all of the algorithms we shall present halt with probability 1 on all inputs", to be
verified through the criteria of Examples 9.1-9.4.

The only formal content is the halting convention, whose canonical owner is the existing
unbundled family predicate `ProbabilisticAlgorithm.HaltsWithProbabilityOneOnAllInputs` in
`Ch9/Remark_9_2_1_HaltsAlmostSurely.lean` (with its almost-everywhere bridge
`haltsWithProbabilityOne_iff_ae`). The sentences about the level of reasoning are prose, not
a formal proposition, and are recorded here as a comment only.
-/

open MeasureTheory

open ProbabilisticAlgorithm

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]

/- Proposition 9.2.1: the standing convention that every presented algorithm halts with
probability 1 on all inputs is the existing family predicate over the input type `X`, the
execution distributions `P` and the halting events `halt`, together with its pointwise
specification and its almost-everywhere bridge; the commands below are the labeled canonical
checks of that API. -/
#check ProbabilisticAlgorithm.HaltsWithProbabilityOneOnAllInputs
#check ProbabilisticAlgorithm.haltsWithProbabilityOneOnAllInputs_iff
#check @ProbabilisticAlgorithm.haltsWithProbabilityOne_iff_ae
