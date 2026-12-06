/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_2_10_Complement
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_2_10_Closure

/-!
# `Theorem 8.2.2`: complementing members preserves `k`-wise independence

The source states this result as Theorem 8.3: if `{A i}_{i ∈ I}` is a finite family of events
that is `k`-wise independent (Definition 8.2.4), and `J ⊆ I`, then the family obtained by
replacing `A i` with its complement for `i ∈ J` and leaving `A i` unchanged otherwise is again
`k`-wise independent.

The event predicate is the existing `ProbabilityTheory.eventKWiseIndep`, and the complemented
family is the existing `ProbabilityTheory.complFamily A J`. The closure theorem
`ProbabilityTheory.eventKWiseIndep_compl` and the construction `ProbabilityTheory.complFamily`
are stated in `Ch8.Remark_8_2_10_Closure` and `Ch8.Remark_8_2_10_Complement`, which announce the
same result; this file records the labeled source entry and its finite-index formulation.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω : Type u} {ι : Type v} [MeasurableSpace Ω]

/-- `Theorem 8.2.2` (source Theorem 8.3). Let `{A i}_{i ∈ I}` be a finite family of `k`-wise
independent events and `J ⊆ I`. Then the family `A'` with `A' i = A i` for `i ∈ J` and
`A' i = (A i)ᶜ` for `i ∉ J`, concretely `complFamily A J`, is also `k`-wise independent. -/
theorem eventKWiseIndep_compl_finite {A : ι → Set Ω} {k : ℕ} {μ : Measure Ω} [Finite ι]
    (hA : ∀ i, MeasurableSet (A i)) (J : Set ι) (h : eventKWiseIndep A k μ) :
    eventKWiseIndep (complFamily A J) k μ :=
  by
    classical
    intro s hs
    have h' := h s hs
    rw [iIndepSet_iff_iIndep] at h' ⊢
    have he (B : Set Ω) :
        MeasurableSpace.generateFrom {Bᶜ} = MeasurableSpace.generateFrom {B} := by
      apply le_antisymm <;> apply MeasurableSpace.generateFrom_le
      · intro t ht
        rw [Set.mem_singleton_iff.mp ht]
        exact (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton B)).compl
      · intro t ht
        rw [Set.mem_singleton_iff.mp ht]
        simpa only [compl_compl] using
          (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton Bᶜ)).compl
    have hgen : (fun i => MeasurableSpace.generateFrom {s.restrict (complFamily A J) i}) =
        (fun i => MeasurableSpace.generateFrom {s.restrict A i}) := by
      funext i
      change MeasurableSpace.generateFrom {complFamily A J i} =
        MeasurableSpace.generateFrom {A i}
      by_cases hi : (i : ι) ∈ J
      · simpa only [complFamily, hi, if_true] using he (A i)
      · simp only [complFamily, hi, if_false]
    rwa [hgen]

/-- Keep the events with index in `J`, and take the complement of every other event. -/
theorem eventKWiseIndep_keep_indices_finite {A : ι → Set Ω} {k : ℕ} {μ : Measure Ω} [Finite ι]
    (hA : ∀ i, MeasurableSet (A i)) (J : Set ι) (h : eventKWiseIndep A k μ) :
    eventKWiseIndep (complFamily A Jᶜ) k μ :=
  eventKWiseIndep_compl_finite hA Jᶜ h

end ProbabilityTheory
