/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Data.Countable.Defs
public import Mathlib.Logic.Denumerable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_11_1

/-!
# Definition 8.10.1: discrete probability distribution

The source says: if the sample space `Ω` is *countable*, that is, either finite or countably
infinite (§A3), then the distribution is called a **discrete probability distribution**.

Mathlib already owns the carrier of a distribution given by masses summing to one: `PMF Ω`
(`PMF.hasSum_coe_one`, `PMF.tsum_coe`). The only content added by the source item is the side
condition on the sample space, so the source-facing owner is the Prop-valued predicate
`ProbabilityTheory.PMF.IsDiscrete p` on a distribution `p : PMF Ω`, defined by `Countable Ω`.
The finite/countably-infinite dichotomy is exposed as a companion equivalence, with separate
introduction lemmas for each branch.
-/

universe u

public section

namespace ProbabilityTheory.PMF

/-- Definition 8.10.1. A probability distribution `p` on a sample space `Ω` is called a
*discrete probability distribution* when its sample space is countable, that is, either finite
or countably infinite (see §A3). The distribution itself is the `PMF Ω` value `p`, a mass
function `P : Ω → ℝ≥0` with `∑' ω : Ω, P ω = 1`; this predicate records the admissibility
condition on that sample space. -/
def IsDiscrete {Ω : Type u} (p : PMF Ω) : Prop :=
  Countable Ω

/-- Discreteness unfolded: exactly countability of the sample space `Ω` of `p`. -/
theorem isDiscrete_iff {Ω : Type u} (p : PMF Ω) : IsDiscrete p ↔ Countable Ω :=
  Iff.rfl

/-- Definition 8.10.1. A distribution is discrete exactly when its sample space is finite or
countably infinite (see §A3). -/
theorem isDiscrete_iff_finite_or_countablyInfinite {Ω : Type u} (p : PMF Ω) :
    IsDiscrete p ↔ Finite Ω ∨ Ch8.Definition_8_11_1.CountablyInfinite Ω :=
  sorry

/-- Discreteness depends only on the sample space, not on the particular distribution. -/
theorem isDiscrete_sampleSpace_iff {Ω : Type u} (p q : PMF Ω) : IsDiscrete p ↔ IsDiscrete q :=
  Iff.rfl

/-- The finite branch: a distribution on a finite sample space is discrete. -/
theorem isDiscrete_of_finite {Ω : Type u} [Finite Ω] (p : PMF Ω) : IsDiscrete p :=
  sorry

/-- The countably infinite branch: a distribution on a countably infinite sample space is
discrete. -/
theorem isDiscrete_of_countablyInfinite {Ω : Type u} (p : PMF Ω)
    (h : Ch8.Definition_8_11_1.CountablyInfinite Ω) : IsDiscrete p :=
  Ch8.Definition_8_11_1.countable_of_countablyInfinite Ω h

end ProbabilityTheory.PMF

end

/-
Reuse block for Definition 8.10.1: mathlib owns the distribution as `PMF Ω`, a mass function
with total mass one (`PMF.hasSum_coe_one`, `PMF.tsum_coe`); `Countable Ω` is mathlib's
"finite or countably infinite" sample space, with `nonempty_denumerable_iff` and
`nonempty_denumerable` matching §A3. The checks below are fully qualified.
-/
#check @PMF
#check @PMF.hasSum_coe_one
#check @Countable
#check @nonempty_denumerable_iff
#check @nonempty_denumerable
