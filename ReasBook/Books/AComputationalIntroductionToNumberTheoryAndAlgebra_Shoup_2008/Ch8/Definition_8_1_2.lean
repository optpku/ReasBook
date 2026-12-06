/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic

/-!
# Definition 8.1.2: the sample space of a probability distribution

The source defines a probability distribution `P : Ω → [0, 1]` on a finite, non-empty set `Ω` by the
normalization `∑_{ω ∈ Ω} P ω = 1`, and then names `Ω` the *sample space* of `P`. No new
mathematical object is introduced: the sample space is the domain of `P`.

In Lean, the distribution together with its domain is the bundled type `PMF Ω`, whose carrier type
parameter `Ω` is the sample space. The labeled reuse block below records that canonical owner and
its support; no separate sample-space object, accessor, or restated theorem is introduced.
-/

/-
Definition 8.1.2: The set `Ω` is called the sample space of `P`. For a probability distribution
`P` on a finite sample space, the formal owner is `PMF Ω`, whose carrier type `Ω` is exactly the
source's sample space; `PMF.support` is its subset of outcomes of positive mass. The source's
"set `Ω`" is a type in Lean, so it is carried by the type parameter rather than by a separate owner.
-/
#check (PMF : Type → Type)
#check @PMF.support
#check @PMF.mem_support_iff
