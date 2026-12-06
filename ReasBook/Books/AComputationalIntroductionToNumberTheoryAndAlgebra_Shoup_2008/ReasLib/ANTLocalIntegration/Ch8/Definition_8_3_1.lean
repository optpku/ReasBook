/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable

/-!
# Definition 8.3.1: random variables and the point mass `P[X = s]`

Let `P` be a probability distribution on a sample space `Ω`. A *random variable* `X` is a function
`X : Ω → S` with values in some set `S`; the values are not required to be real. For `s ∈ S` the
notation "`X = s`" denotes the event `{ω ∈ Ω : X ω = s}`, and the point mass is the sum of `P` over
that fiber:

  `P[X = s] = ∑_{ω ∈ X⁻¹({s})} P(ω)`.

`P : PMF Ω` is the project's probability-distribution owner for the finite sample space
(`[Fintype Ω]`, as in Definition 8.1.1), and `X : Ω → S` is the random variable. The reusable
event, fiber sums, and real-valued specializations live in
`Ch8/Definition_8_3_1_RandomVariable.lean`; the labeled source-facing declarations below are thin
consumers, and the trailing `#check` block records the canonical mathlib reuse.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace ProbabilityTheory

universe u v

/-- Definition 8.3.1 (1): a random variable on the sample space `Ω` with values in a set `S` is a
plain function `X : Ω → S`, with no real-valuedness required, and for `s ∈ S` the event "`X = s`" is
the preimage `X ⁻¹' {s}`. The canonical owner of the event is `rvEvent X s`, with
`rvEvent X s = X ⁻¹' {s}` definitionally. -/
theorem randomVariable_event_eq_preimage_singleton {Ω : Type u} {S : Type v} (X : Ω → S) (s : S) :
    {ω | X ω = s} = X ⁻¹' {s} := sorry

/-- Definition 8.3.1 (2): a real-valued random variable is a random variable with `S = ℝ`; for
`s : ℝ` the event "`X = s`" is again `{ω ∈ Ω : X ω = s} = X ⁻¹' {s}`. -/
theorem realValued_randomVariable_event_eq_preimage_singleton {Ω : Type u} (X : Ω → ℝ) (s : ℝ) :
    {ω | X ω = s} = X ⁻¹' {s} := sorry

/-- Definition 8.3.1 (3): it is immediate from the definition that the point mass `P[X = s]` on the
finite sample space `Ω` is the sum `∑_{ω ∈ X⁻¹({s})} P(ω)` of the probability distribution
`p : PMF Ω` over the fiber of `s`. The sum is over the finite sample space `Ω`, and
`p.toMeasure (rvEvent X s)` is the PMF measure of the event "`X = s`". -/
theorem pointMass_eq_sum_fiber {Ω : Type u} {S : Type v} [MeasurableSpace Ω] [MeasurableSpace S]
    [Fintype Ω] [MeasurableSingletonClass Ω] [MeasurableSingletonClass S] [DecidableEq S] (p : PMF Ω) (X : Ω → S) (s : S) :
    p.toMeasure (rvEvent X s) = ∑ ω ∈ Finset.univ.filter (fun ω ↦ X ω = s), p ω := sorry

end ProbabilityTheory

/-
Definition 8.3.1 canonical reuse: `rvEvent` is the owner of the event "`X = s`", with defining
equation `rvEvent_def` and membership form `mem_rvEvent_iff`;
`ProbabilityTheory.rvEvent_toMeasure_eq_sum` is the ENNReal form of the source identity and
`ProbabilityTheory.PMF.map_apply_singleton_eq_fiber_sum_spec` is its law-side reading. Mathlib owns
the underlying fiber-sum identity (`MeasureTheory.sum_measure_preimage_singleton`) and the PMF
pushforward point mass (`PMF.map_apply`).
-/
#check @ProbabilityTheory.rvEvent
#check @ProbabilityTheory.rvEvent_def
#check @ProbabilityTheory.mem_rvEvent_iff
#check @ProbabilityTheory.rvEvent_toMeasure_eq_sum
#check @ProbabilityTheory.PMF.map_apply_singleton_eq_fiber_sum_spec
#check @MeasureTheory.sum_measure_preimage_singleton
