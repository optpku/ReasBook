/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Example 8.3.2: indicator variables

The *indicator variable* of an event `A` on a sample space `Ω` is the real-valued function `X`
equal to `1` on `A` and `0` on `Ω \ A`, i.e. the characteristic function of `A`. Its law is the
Bernoulli trial with success probability `P[A]`, and the pointwise identities `1 - X`, `X * Y`,
`X + Y - X * Y` record the indicators of the complement, the intersection, and the union of
events, while `X + Y` does so for disjoint events. The law is stated as the Bernoulli measure
`bernoulliMeasure 1 0`, and the two-case description of `X` is captured by `indicator_apply` (for
a decidable membership test) or, with no decidability side condition, by the value equivalences
`indicator_eq_one_iff` and `indicator_eq_zero_iff`. The measure law `Measure.map (indicator A)
p.toMeasure = bernoulliMeasure 1 0` is accompanied by the event probabilities
`p.toMeasure (rvEvent (indicator A) 1)` and `p.toMeasure (rvEvent (indicator A) 0)`.

The canonical owner `ProbabilityTheory.indicator` is a thin bundle-free definition over mathlib's
`Set.indicator`; the value formula, the law of the indicator variable, and the arithmetic
identities are its companion API.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

@[expose] public section

namespace ProbabilityTheory

/-- Example 8.3.2, indicator function: the indicator variable `indicator A : Ω → ℝ` of an event
`A ⊆ Ω` is the function equal to `1` on `A` and `0` on `Ω \ A`. It is the real-valued
characteristic function of `A`, realized as `Set.indicator A (fun _ ↦ 1)`. -/
noncomputable def indicator {Ω : Type u} (A : Set Ω) : Ω → ℝ := A.indicator (fun _ ↦ 1)

/-- Example 8.3.2, values of the indicator: for a decidable membership test,
`indicator A ω = 1` when `ω ∈ A` and `indicator A ω = 0` when `ω ∉ A`. The decidability
premise only selects the branch; without it, use `indicator_eq_one_iff` and
`indicator_eq_zero_iff`. -/
theorem indicator_apply {Ω : Type u} (A : Set Ω) (ω : Ω) [Decidable (ω ∈ A)] :
    indicator A ω = if ω ∈ A then 1 else 0 := sorry

/-- Example 8.3.2, indicator equals one: `indicator A ω = 1` exactly when `ω ∈ A`, so the event
`A` is recovered from the indicator variable as the event `{ω | indicator A ω = 1}`. -/
theorem indicator_eq_one_iff {Ω : Type u} (A : Set Ω) (ω : Ω) :
    indicator A ω = 1 ↔ ω ∈ A := sorry

/-- Example 8.3.2, indicator equals zero: `indicator A ω = 0` exactly when `ω ∉ A`, so the
complement `Aᶜ` is the event `{ω | indicator A ω = 0}`. -/
theorem indicator_eq_zero_iff {Ω : Type u} (A : Set Ω) (ω : Ω) :
    indicator A ω = 0 ↔ ω ∉ A := sorry

/-- Example 8.3.2, complement: if `X` is the indicator variable of an event `A`, then `1 - X` is
the indicator variable of the complement `Aᶜ`. -/
theorem indicator_compl {Ω : Type u} (A : Set Ω) :
    indicator Aᶜ = fun ω ↦ 1 - indicator A ω := sorry

/-- Example 8.3.2, intersection: if `X` and `Y` are the indicator variables of events `A` and `B`,
then the product `X * Y` is the indicator variable of the intersection `A ∩ B`. -/
theorem indicator_inter {Ω : Type u} (A B : Set Ω) :
    indicator (A ∩ B) = fun ω ↦ indicator A ω * indicator B ω := sorry

/-- Example 8.3.2, union: if `X` and `Y` are the indicator variables of events `A` and `B`, then
`X + Y - X * Y` is the indicator variable of the union `A ∪ B`. -/
theorem indicator_union {Ω : Type u} (A B : Set Ω) :
    indicator (A ∪ B) =
      fun ω ↦ indicator A ω + indicator B ω - indicator A ω * indicator B ω := sorry

/-- Example 8.3.2, disjoint union: if the events `A` and `B` are disjoint (`A ∩ B = ∅`), then the
sum `X + Y` of their indicator variables is the indicator variable of the union `A ∪ B`. -/
theorem indicator_union_of_disjoint {Ω : Type u} {A B : Set Ω} (hAB : Disjoint A B) :
    indicator (A ∪ B) = fun ω ↦ indicator A ω + indicator B ω := sorry

/-- Example 8.3.2, distribution: for a probability distribution `p` on a sample space `Ω` and a
measurable event `A`, the law of the indicator variable `X = indicator A` is the Bernoulli measure
`Ber(1, 0, P[A])` on `ℝ`, giving mass `P[A] = p.toMeasure A` to `1` (event occurs) and the remaining
mass to `0` (event does not occur). The law is the pushforward `Measure.map (indicator A) p.toMeasure`,
which is a `Measure ℝ`, and the Bernoulli success probability is the unit-interval element with
underlying real `(p.toMeasure A).toReal`. -/
theorem map_indicator_eq_bernoulli {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF Ω) {A : Set Ω} (hA : MeasurableSet A) :
    Measure.map (indicator A) p.toMeasure =
      (bernoulliMeasure (1 : ℝ) (0 : ℝ) ⟨ENNReal.toReal (p.toMeasure A), by sorry⟩ :
        Measure ℝ) := sorry

/-- Example 8.3.2, success probability: the probability that the indicator variable `X` of a
measurable event `A` takes the value `1` is `P[X = 1] = P[A]`, written as the event probability
`p.toMeasure (rvEvent (indicator A) 1) = p.toMeasure A`. -/
theorem indicator_map_eq_one {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF Ω) {A : Set Ω} (hA : MeasurableSet A) :
    p.toMeasure (rvEvent (indicator A) (1 : ℝ)) = p.toMeasure A := sorry

/-- Example 8.3.2, failure probability: the probability that the indicator variable `X` of a
measurable event `A` takes the value `0` is `P[X = 0] = 1 - P[A]`, here in the equivalent form
`P[X = 0] = P[Aᶜ]`, written as the event probability
`p.toMeasure (rvEvent (indicator A) 0) = p.toMeasure Aᶜ`. -/
theorem indicator_map_eq_zero {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF Ω) {A : Set Ω} (hA : MeasurableSet A) :
    p.toMeasure (rvEvent (indicator A) (0 : ℝ)) = p.toMeasure Aᶜ := sorry

/-- Example 8.3.2, failure probability in complement form: the probability that the indicator
variable `X` of a measurable event `A` takes the value `0` is `P[X = 0] = 1 - P[A]`, written in
`ℝ≥0∞` as `p.toMeasure (rvEvent (indicator A) 0) = 1 - p.toMeasure A`. -/
theorem indicator_map_eq_zero_compl {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF Ω) {A : Set Ω} (hA : MeasurableSet A) :
    p.toMeasure (rvEvent (indicator A) (0 : ℝ)) = 1 - p.toMeasure A := sorry

end ProbabilityTheory

end
