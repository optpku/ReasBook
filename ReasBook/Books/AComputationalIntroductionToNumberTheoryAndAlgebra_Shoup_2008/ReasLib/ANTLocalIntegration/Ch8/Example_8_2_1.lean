/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_2_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Example_8_1_2
public import Mathlib.Probability.UniformOn

/-!
# Example 8.2.1 — the conditional law of a uniform distribution is uniform on the event

Suppose `P` is the uniform distribution on a non-empty finite sample space `Ω` (mathlib's
`uniformOn Set.univ`, carried as the probability mass function `(uniformOn Set.univ).toPMF`), and
let `B ⊆ Ω` be an event with `P[B] ≠ 0`. Then the conditional distribution given `B` is the
uniform distribution on `B`: conditioning leaves the uniform mass spread over `B`.

The main owner is the measure-level equality between mathlib's conditional measure
`ProbabilityTheory.cond (uniformOn Set.univ) B` and the canonical uniform law
`ProbabilityTheory.uniformOn B`. The event reading is an atomic companion, and the existing PMF
owner `ProbabilityTheory.PMF.condPMF` is related to the measure owner through
`PMF.condPMF_toMeasure_cond`. Point masses `1/|B|` on `B` and `0` off `B` are supplied by
mathlib's `uniformOn_singleton`, not by separate branch declarations.
-/

open MeasureTheory ProbabilityTheory Measure
open scoped ENNReal

noncomputable section

public section

universe u

namespace ProbabilityTheory

/-- Example 8.2.1 — conditioning the uniform distribution on a nonzero-mass event `B` yields the
uniform distribution on `B`: the conditional measure `(uniformOn Set.univ)[|B]` equals
`uniformOn B`. -/
theorem cond_uniformOn_univ_eq_uniformOn {Ω : Type u} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] [Nonempty Ω] (B : Set Ω)
    (hB : (uniformOn (Set.univ : Set Ω)) B ≠ 0) :
    (uniformOn (Set.univ : Set Ω))[|B] = uniformOn B := sorry

/-- Event-level reading of conditioning the uniform distribution on a nonzero-mass event: for any
event `A`, the conditional probability of `A` given `B` equals `uniformOn B A`. -/
theorem cond_uniformOn_univ_apply {Ω : Type u} [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] [Fintype Ω] [Nonempty Ω] (B A : Set Ω)
    (hB : (uniformOn (Set.univ : Set Ω)) B ≠ 0) :
    (uniformOn (Set.univ : Set Ω))[|B] A = uniformOn B A := sorry

end ProbabilityTheory

namespace ProbabilityTheory.PMF

/-- Bridge from `cond_uniformOn_univ_eq_uniformOn` to the PMF-level conditional law: the measure
underlying `condPMF (uniformOn Set.univ).toPMF B hB` is `uniformOn B`. -/
theorem condPMF_uniformOn_eq {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Ω] [Nonempty Ω] (B : Set Ω)
    (hB : (uniformOn (Set.univ : Set Ω)).toPMF.toMeasure B ≠ 0) :
    (condPMF (uniformOn (Set.univ : Set Ω)).toPMF B
      hB).toMeasure = uniformOn B := sorry

end ProbabilityTheory.PMF

end

end
