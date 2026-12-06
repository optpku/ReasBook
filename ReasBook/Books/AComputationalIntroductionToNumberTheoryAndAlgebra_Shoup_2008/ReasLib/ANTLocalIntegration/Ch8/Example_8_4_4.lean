/-
Authors: Yankun Wang
-/

module

public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_3_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_4_1

/-!
# Example 8.4.4: inclusion–exclusion through indicator variables

For an event `B ⊆ Ω`, the indicator variable is `ProbabilityTheory.indicator B`, the real-valued
function with `indicator B ω = δ_ω[B] = 1` for `ω ∈ B` and `0` otherwise. Writing
`A := ⋃ i ∈ I, A i` and `A_J := ⋂ i ∈ J, A i` for a finite index set `I`, equation (8.8)
becomes the pointwise identity
`X_A = ∑_{∅ ≠ J ⊆ I} (-1)^(|J| - 1) X_{A_J}`, which is declaration (1); taking expectations
`E[X] = ∑ ω, X ω * P(ω)` of both sides gives the probability inclusion–exclusion formula of
Theorem 8.1, which is declaration (2). The pointwise layer is a direct instance of mathlib's
`Finset.indicator_biUnion_eq_sum_powerset`; the expectation layer is the finite-PMF consequence
of it.

The source prints this example as Example 8.32 and refers to Theorem 8.1.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators

universe u

@[expose] public section

-- Canonical mathlib owner of the pointwise indicator identity behind clause (1).
#check @Finset.indicator_biUnion_eq_sum_powerset

namespace ProbabilityTheory

namespace PMF

/-- Example 8.4.4 (1): the indicator variable of the union `⋃ i ∈ I, A i` of a finite family of
events is the alternating sum `∑_{∅ ≠ J ⊆ I} (-1)^(|J| - 1) X_{A_J}` of the indicator
variables of the intersections `A_J = ⋂ i ∈ J, A i`, in the form
`∑_{∅ ≠ J ⊆ I} (-1)^(|J| + 1) * X_{A_J}` of equation (8.8). -/
theorem indicator_biUnion {Ω ι : Type u} (s : Finset ι) (A : ι → Set Ω) (ω : Ω) :
    indicator (⋃ i ∈ s, A i) ω =
      ∑ t ∈ s.powerset with t.Nonempty,
        (-1 : ℝ) ^ (t.card + 1) * indicator (⋂ i ∈ t, A i) ω := sorry

/-- Example 8.4.4 (2): taking the expectation with respect to a probability distribution `p` on a
finite sample space of the identity of equation (8.8) gives
`E[X_A] = ∑_{∅ ≠ J ⊆ I} (-1)^(|J| - 1) E[X_{A_J}]`, i.e. the probability
inclusion–exclusion formula `P[A] = ∑_{∅ ≠ J ⊆ I} (-1)^(|J| - 1) P[A_J]` of Theorem 8.1,
since `P[B] = E[X_B]`. -/
theorem expectation_indicator_biUnion {Ω ι : Type u} [Fintype Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] (p : PMF Ω) (s : Finset ι) (A : ι → Set Ω) :
    expectation p (indicator (⋃ i ∈ s, A i)) =
      ∑ t ∈ s.powerset with t.Nonempty,
        (-1 : ℝ) ^ (t.card + 1) * expectation p (indicator (⋂ i ∈ t, A i)) := sorry

end PMF

end ProbabilityTheory
