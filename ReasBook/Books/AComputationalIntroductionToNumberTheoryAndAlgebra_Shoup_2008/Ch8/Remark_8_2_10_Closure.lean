/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_2_10_Complement

/-!
# Complement closure of `k`-wise independence (Remark 8.2.10)

If a measurable family of events is `k`-wise independent, then the family obtained by
complementing any number of its members is again `k`-wise independent. This module owns the
biconditional companion `eventKWiseIndep_compl_iff`; the labeled forward source entry
`eventKWiseIndep_compl` lives in `Ch8/Remark_8_2_10.lean`. The predicate is the project owner
`eventKWiseIndep`, which reuses mathlib's `iIndepSet` on finite subfamilies; the complemented
family is `complFamily`.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω ι : Type*} [MeasurableSpace Ω] {A : ι → Set Ω} {k : ℕ} {μ : Measure Ω}

/-- For a measurable event family `A`, `k`-wise independence of `A` with respect to `μ` is
equivalent to `k`-wise independence of the family obtained by complementing the members indexed
by `J : Set ι`, since complementing twice recovers `A`. This is a corollary of the forward
closure and the involution `complFamily_complFamily`, not the source claim itself. -/
theorem eventKWiseIndep_compl_iff (hA : ∀ i, MeasurableSet (A i)) (J : Set ι) :
    eventKWiseIndep A k μ ↔
      eventKWiseIndep (complFamily A J) k μ :=
  sorry

end ProbabilityTheory
