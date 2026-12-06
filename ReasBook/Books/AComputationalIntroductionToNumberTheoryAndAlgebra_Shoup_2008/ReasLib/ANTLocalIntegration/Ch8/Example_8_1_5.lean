/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_1_3_EventMass
public import Mathlib.Probability.Distributions.Uniform

/-!
# Event probabilities under the uniform distribution

For the uniform distribution on a finite nonempty sample space, the probability of any finite
event is the ratio of its cardinality to the cardinality of the sample space. This is the
source's Example 8.1.5, whose body is printed as Example 8.5.
-/

open scoped BigOperators

@[expose] public section

namespace ProbabilityTheory

/-- Example 8.1.5 (printed as Example 8.5 in the source body). If `P` is the uniform
distribution on a finite nonempty set `Ω` and `A` is a subset of `Ω`, then
`P[A] = |A| / |Ω|`, where `P[A]` is `eventMass (PMF.uniformOfFintype Ω) A`. -/
theorem eventMass_uniformOfFintype_toReal {Ω : Type u} [Fintype Ω] [Nonempty Ω]
    (A : Finset Ω) :
    (eventMass (PMF.uniformOfFintype Ω) A).toReal = (A.card : ℝ) / (Fintype.card Ω : ℝ) :=
  sorry

end ProbabilityTheory
