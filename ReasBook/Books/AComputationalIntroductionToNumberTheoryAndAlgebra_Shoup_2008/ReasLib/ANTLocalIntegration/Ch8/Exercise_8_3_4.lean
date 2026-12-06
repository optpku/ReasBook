/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ENNReal.Basic

/-!
# Exercise 8.3.4: an independent uniform index hits each value with probability `1 / |T|`

If `Y'` is uniformly distributed over a finite set `T` and is independent of the pair `(X, Y)`,
then for any predicate `φ` on `S × T` the event "`φ (X, Y)` holds and `Y = Y'`" has probability
`P[φ (X, Y)] / |T|`: the independent copy `Y'` decides whether the exceptional coincidence of the
second coordinate happens, and it does so with the uniform weight `1 / |T|`.
-/

open MeasureTheory ProbabilityTheory

open scoped ENNReal

universe u v w

namespace ProbabilityTheory

public section

/-- Exercise 8.3.4 (the source prints this item as "EXERCISE 8.15").

Suppose `X` takes values in `S` and `Y`, `Y'` take values in the finite set `T`. If `Y'` is
uniformly distributed over `T` and `(X, Y)` is independent of `Y'`, then for a predicate `φ` on
`S × T` the probability that `φ (X, Y)` holds together with the coincidence `Y = Y'` equals
`P[φ (X, Y)] / |T|`:

`μ ({ω | φ (X ω) (Y ω)} ∩ {ω | Y ω = Yc ω}) = μ {ω | φ (X ω) (Y ω)} / (Fintype.card T : ℝ≥0∞)`.

Here `φ` is a predicate on `S × T`, written curried as `φ : S → T → Prop`; the source's
`P[φ (X, Y)]` is the `μ`-measure of the event `{ω | φ (X ω) (Y ω)}`. -/
theorem measure_inter_eq_div_card {Ω : Type u} {S : Type v} {T : Type w} [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] [Fintype T] [Nonempty T] [MeasurableSingletonClass T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → S) (Y Yc : Ω → T) (φ : S → T → Prop)
    (hX : Measurable X) (hY : Measurable Y) (hYc : Measurable Yc)
    (hφ : MeasurableSet {st : S × T | φ st.1 st.2})
    (hYc_unif : Measure.map Yc μ = uniformOn (Set.univ : Set T))
    (hindep : IndepFun (fun ω ↦ (X ω, Y ω)) Yc μ) :
    μ ({ω | φ (X ω) (Y ω)} ∩ {ω | Y ω = Yc ω})
      = μ {ω | φ (X ω) (Y ω)} / (Fintype.card T : ℝ≥0∞) := sorry

/-- The coincidence event `{ω | Y ω = Y' ω}` restricts the ambient event `{ω | φ (X ω) (Y ω)}` to
the union, over the values `t : T` of the second coordinate, of the pieces where `Y` and `Y'`
simultaneously take the value `t`. This is the per-value decomposition behind
`measure_inter_eq_div_card`. -/
theorem inter_eq_iUnion {Ω : Type u} {S : Type v} {T : Type w} (X : Ω → S) (Y Yc : Ω → T)
    (φ : S → T → Prop) :
    {ω | φ (X ω) (Y ω)} ∩ {ω | Y ω = Yc ω}
      = ⋃ t : T, ({ω | φ (X ω) (Y ω)} ∩ {ω | Y ω = t}) ∩ {ω | Yc ω = t} := sorry

end

end ProbabilityTheory

-- Canonical reuse: the ambient notions named by this exercise.
#check @ProbabilityTheory.IndepFun
#check @ProbabilityTheory.uniformOn
#check @ProbabilityTheory.uniformOn_apply_finset
#check @ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ
#check @MeasureTheory.Measure.map
#check @ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul
