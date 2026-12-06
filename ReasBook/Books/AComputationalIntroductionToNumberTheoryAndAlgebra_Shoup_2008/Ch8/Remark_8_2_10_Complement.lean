/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_4_EventWiseIndependence

/-!
# Complementing selected members of an event family (Remark 8.2.10)

The event-family construction behind `Remark 8.2.10` and `Theorem 8.2.2`: complement exactly the
members indexed by a chosen set `J : Set ι` and leave the other members unchanged.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω ι : Type*}

/-- The event family with the members indexed by `J` complemented, i.e. the family with `A i`
replaced by `(A i)ᶜ` for `i ∈ J` and by `A i` otherwise. -/
def complFamily (A : ι → Set Ω) (J : Set ι) : ι → Set Ω :=
  open Classical in
  fun i ↦ if i ∈ J then (A i)ᶜ else A i

/-- Membership-wise unfolding of `complFamily`: at index `i` the family takes the value
`(A i)ᶜ` when `i ∈ J` and the value `A i` otherwise. -/
theorem complFamily_apply (A : ι → Set Ω) (J : Set ι) (i : ι) :
    complFamily A J i = open Classical in if i ∈ J then (A i)ᶜ else A i :=
  sorry

variable {A : ι → Set Ω} {J : Set ι}

/-- Complementing the selected members twice recovers the original family:
`complFamily (complFamily A J) J = A`. -/
theorem complFamily_complFamily :
    complFamily (complFamily A J) J = A :=
  sorry

end ProbabilityTheory
