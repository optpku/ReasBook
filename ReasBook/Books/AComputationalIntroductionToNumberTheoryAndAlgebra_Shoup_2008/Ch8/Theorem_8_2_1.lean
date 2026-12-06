/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_4_EventWiseIndependence

/-!
# Independence is preserved by complementing an event

If events `A` and `B` are independent with respect to a measure `μ`, then so are `A` and the
complement `Bᶜ` of `B`. The reusable predicate `ProbabilityTheory.IndepSet` is mathlib's owner of
two-event independence; this file carries the source's forward implication as a thin named
theorem on that predicate.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

universe u

/-- `Theorem 8.2.1`. If the events `A` and `B` are independent with respect to `μ`, then the
events `A` and `Bᶜ` are independent with respect to `μ`. -/
theorem indepSet_compl_right_forward
    {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {A B : Set Ω}
    (h : IndepSet A B μ) : IndepSet A Bᶜ μ := by
  have hgen : MeasurableSpace.generateFrom ({Bᶜ} : Set (Set Ω)) =
      MeasurableSpace.generateFrom ({B} : Set (Set Ω)) := by
    apply le_antisymm
    · apply MeasurableSpace.generateFrom_le
      intro t ht
      obtain rfl : t = Bᶜ := Set.mem_singleton_iff.mp ht
      exact (MeasurableSpace.measurableSet_generateFrom
        (Set.mem_singleton B)).compl
    · apply MeasurableSpace.generateFrom_le
      intro t ht
      rw [Set.mem_singleton_iff.mp ht]
      simpa only [compl_compl] using
        (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton Bᶜ)).compl
  rw [IndepSet_iff_Indep, hgen]
  exact (IndepSet_iff_Indep A B μ).mp h

end ProbabilityTheory
