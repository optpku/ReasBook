/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_2_10_Complement
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_2_10_Closure

/-!
# Remark 8.2.10: complementing members preserves `k`-wise independence

The remark announces Theorem 8.3: if a family of events is `k`-wise independent, then the family
obtained by complementing any number of its members is also `k`-wise independent.

The complemented-family construction `ProbabilityTheory.complFamily` lives in
`Ch8.Remark_8_2_10_Complement`; the labeled forward source entry
`ProbabilityTheory.eventKWiseIndep_compl` is stated in this file, and the biconditional companion
`ProbabilityTheory.eventKWiseIndep_compl_iff` lives in `Ch8.Remark_8_2_10_Closure`. This file
imports both and records the canonical reusable API of the remark.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {A : ι → Set Ω} {k : ℕ} {μ : Measure Ω}

/-- `Remark 8.2.10`. If the measurable event family `A : ι → Set Ω` is `k`-wise independent with
respect to `μ`, then so is the family obtained by complementing the members indexed by
`J : Set ι`: `complFamily A J`, i.e. the family with `A i` replaced by `(A i)ᶜ` for `i ∈ J`. -/
theorem eventKWiseIndep_compl (hA : ∀ i, MeasurableSet (A i)) (J : Set ι)
    (h : eventKWiseIndep A k μ) :
    eventKWiseIndep (complFamily A J) k μ :=
  sorry

end ProbabilityTheory

section CanonicalOwners

-- The remark is stated on the project predicate `eventKWiseIndep`, which unfolds to mathlib's
-- `iIndepSet` on finite subfamilies; these are the canonical owners used.
#check @ProbabilityTheory.eventKWiseIndep
#check @ProbabilityTheory.eventKWiseIndep_iff_forall_finset_card_le
#check @ProbabilityTheory.iIndepSet.meas_biInter
#check @ProbabilityTheory.iIndepSet_iff_meas_biInter

end CanonicalOwners
