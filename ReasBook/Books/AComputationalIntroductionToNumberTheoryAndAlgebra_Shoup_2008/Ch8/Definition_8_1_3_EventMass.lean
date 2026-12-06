/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.ENNReal.BigOperators
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Event probabilities on a finite sample space

For a probability distribution `p : PMF Ω` and a finite event `A : Finset Ω`, the event
probability is the non-negative mass `∑ ω ∈ A, p ω`. This is Definition 8.1.3 of the source
(equation (8.2)), with the finite event represented by a finset whose coercion is the underlying
set of the sample space. The event mass is the observable `ℝ≥0∞` quantity owned by
`PMF.toOuterMeasure`; the declarations below record the finite-sum formula, the real-valued
reading, the measure bridge, and the atomic-event specialization.
-/

open scoped BigOperators

@[expose] public section

namespace ProbabilityTheory

/-- The probability of the finite event `A` under the distribution `p : PMF Ω`, namely the
non-negative mass `∑ ω ∈ A, p ω`. -/
noncomputable def eventMass {Ω : Type u} (p : PMF Ω) (A : Finset Ω) : ENNReal :=
  p.toOuterMeasure (A : Set Ω)

/-- The event mass of a finite event is its outer-measure mass under `PMF.toOuterMeasure`. -/
theorem eventMass_apply {Ω : Type u} (p : PMF Ω) (A : Finset Ω) :
    eventMass p A = p.toOuterMeasure (A : Set Ω) := sorry

/-- The event mass of a finite event is the finite sum of the point masses. -/
theorem eventMass_finite_sum {Ω : Type u} (p : PMF Ω) (A : Finset Ω) :
    eventMass p A = ∑ ω ∈ A, p ω := sorry

end ProbabilityTheory
