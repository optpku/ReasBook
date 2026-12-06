/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_9_OmegaCount

/-!
# Definition 20.5.5: the irreducible-factor count `ω(h)` and the step count `S`

Source (Shoup, *A Computational Introduction to Number Theory and Algebra*, §20.4, proof of
Theorem 20.7): for each polynomial `h` dividing `f`, `ω(h)` is the number of irreducible factors of
`h` (multiplicities included), and the step count (source "random variable")

`S := Σ_{n = 1}^{L} Σ_{h ∈ Hₙ} ω(h)²`

sums `ω(h)²` over the partial-factorization blocks `Hₙ` of the `L` iterations of the main loop.

The source's "`h` dividing `f`" is a usage restriction, not new data: divisors of `f` are passed to
`ω` by the downstream analysis. The probabilistic packaging of `S` is recovered by later
expectation theorems; here `S` is the concrete `ℕ`-valued run count of a fixed loop length `L` and
block family `H : Fin L → Finset R[X]`.

The generic owners of these quantities are `EdFComplexity.omegaFactors`, `omegaSqSum` and
`omegaStepCount` in `Ch20/Definition_20_5_9_OmegaCount.lean`; this file is a thin source-facing
entry recording the label and the defining formulas.
-/

open Polynomial

public section

namespace EdFComplexity

/- Definition 20.5.5 (1): for each polynomial `h` dividing `f`, `ω(h)` is the number of
irreducible factors of `h`, i.e. the cardinality of the irreducible-factor multiset of `h`
(Shoup, §20.4, proof of Theorem 20.7). -/
#check EdFComplexity.omegaFactors

/- Definition 20.5.5 (2): the inner block sum `Σ_{h ∈ Hₙ} ω(h)²` over one partial-factorization
block `Hₙ` of an iteration of the main loop. -/
#check EdFComplexity.omegaSqSum

/- Definition 20.5.5 (3): the step count (source "random variable")
`S := Σ_{n = 1}^{L} Σ_{h ∈ Hₙ} ω(h)²`, given the loop length `L` and the block family
`H : Fin L → Finset R[X]` of partial factorizations `H n` (the source sequence `Hₙ`). -/
#check EdFComplexity.omegaStepCount

end EdFComplexity
