/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_4_EventWiseIndependence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_3_2_Independence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import Mathlib.Algebra.GroupWithZero.Indicator

/-!
# Example 8.3.7 (source Example 8.22): independence of events and their indicators

For a finite family of events `A : ι → Set Ω`, the corresponding indicator variable is
`eventIndicator A i = (A i).indicator 1`, taking the value `1` on `A i` and `0` elsewhere.
The labelled statement compares the project's event predicate
`ProbabilityTheory.eventKWiseIndep` with the function-level predicate
`ProbabilityTheory.kWiseIndep` for the indicator family.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

universe u

variable {Ω ι : Type u} {R : Type u}

/-- The indicator variable of a family of events: `eventIndicator A i` is the function which
equals `1` on `A i` and `0` off `A i`, the source's `X i`. -/
noncomputable def eventIndicator [Zero R] [One R] (A : ι → Set Ω) (i : ι) : Ω → R :=
  (A i).indicator (fun _ ↦ (1 : R))

section Values

/-- Defining equation for `eventIndicator`. -/
theorem eventIndicator_apply (R : Type u) [Zero R] [One R] (A : ι → Set Ω) (i : ι) (ω : Ω) :
    eventIndicator A i ω = (A i).indicator (fun _ ↦ (1 : R)) ω :=
  rfl

variable (R : Type u) [MulZeroOneClass R] [Nontrivial R]

/-- In a nontrivial codomain, the indicator variable of `A i` takes the value `1` exactly when
`A i` occurs, i.e. `ω ∈ A i`. -/
theorem eventIndicator_eq_one_iff_mem (A : ι → Set Ω) (i : ι) (ω : Ω) :
    eventIndicator A i ω = (1 : R) ↔ ω ∈ A i :=
  Set.indicator_eq_one_iff_mem R

/-- In a nontrivial codomain, the indicator variable of `A i` takes the value `0` exactly when
`A i` does not occur, i.e. `ω ∉ A i`. -/
theorem eventIndicator_eq_zero_iff_not_mem (A : ι → Set Ω) (i : ι) (ω : Ω) :
    eventIndicator A i ω = (0 : R) ↔ ω ∉ A i :=
  Set.indicator_eq_zero_iff_notMem R

/-- The membership form of the event `X i = 1` of the indicator variable: `ω` lies in
`rvEvent (eventIndicator A i) 1` exactly when `ω ∈ A i`. -/
theorem rvEvent_eventIndicator_apply (A : ι → Set Ω) (i : ι) (ω : Ω) :
    rvEvent (eventIndicator A i : Ω → R) (1 : R) ω ↔ ω ∈ A i :=
  eventIndicator_eq_one_iff_mem R A i ω

/-- The value event `X i = 1` of the indicator variable `eventIndicator A i` is exactly the
original event `A i`. -/
theorem rvEvent_eventIndicator (A : ι → Set Ω) (i : ι) :
    rvEvent (eventIndicator A i : Ω → R) (1 : R) = A i :=
  Set.ext fun ω ↦ eventIndicator_eq_one_iff_mem R A i ω

end Values

/-- Example 8.3.7: for a finite family of events `A` indexed by `I`, every positive integer `k`,
and a probability measure `μ`, the family `A` is `k`-wise independent if and only if its family
of indicator variables `eventIndicator A`, with `X i = 1` on `A i` and `X i = 0` off `A i`, is
`k`-wise independent in the sense of `kWiseIndep`. This is the source's Example 8.22, which is
Theorem 8.3 for the indicator family. -/
theorem eventKWiseIndep_eventIndicator_iff (R : Type u) [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace R] [Zero R] [One R] [Nontrivial R] [MeasurableSingletonClass R]
    {A : ι → Set Ω} (hA : ∀ i, MeasurableSet (A i)) {k : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hk : 0 < k) :
    eventKWiseIndep A k μ ↔ kWiseIndep (eventIndicator A : ι → Ω → R) k μ := sorry

end ProbabilityTheory
