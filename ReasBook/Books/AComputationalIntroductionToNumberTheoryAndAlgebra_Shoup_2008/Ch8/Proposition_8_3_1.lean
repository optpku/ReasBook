/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_3_1_Regular

/-!
# Proposition 8.3.1: uniform distributions push forward along surjective regular maps

The lead-in to the criterion of §8.3 "Random variables" of *A Computational Introduction to
Number Theory and Algebra*, printed there as Theorem 8.4. The reusable owner `Function.Regular`
and the core `Measure.map` pushforward live in the sibling module
`Ch8/Proposition_8_3_1_Regular.lean`; this file holds the source-facing `HasLaw` statement on a
sample space plus its point-mass value companion, and a canonical-reuse block for the ambient
notions.
-/

open MeasureTheory ProbabilityTheory

open scoped ENNReal

universe u v w

@[expose] public section

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace ProbabilityTheory

/-- Proposition 8.3.1 (printed in the source as Theorem 8.4).

Suppose `f : S → T` is a surjective, regular function (every element of the image has the same
number of pre-images) between finite nonempty sets, and that the random variable `X : Ω → S` is
uniformly distributed over `S`, i.e. `HasLaw X (uniformOn Set.univ) μ`. Then `f (X)` is uniformly
distributed over `T`:

`HasLaw (fun ω ↦ f (X ω)) (uniformOn Set.univ) μ`.

The statement is the sample-space-free pushforward
`map_uniformOn_eq_uniformOn_of_surjective_regular` transported along `HasLaw.map_eq`. -/
theorem hasLaw_uniformOn_of_surjective_regular {Ω : Type u} {S : Type v} {T : Type w}
    [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → S} {f : S → T} (hf : Function.Surjective f)
    (hreg : Function.Regular f) (hfm : Measurable f)
    (hX : HasLaw X (uniformOn (Set.univ : Set S)) μ) :
    HasLaw (fun ω ↦ f (X ω)) (uniformOn (Set.univ : Set T)) μ := by
      have hl : HasLaw f (uniformOn (Set.univ : Set T)) (uniformOn (Set.univ : Set S)) :=
        ⟨hfm.aemeasurable, map_uniformOn_eq_uniformOn_of_surjective_regular hf hreg hfm⟩
      exact hl.fun_comp hX

/-- Point-mass reading of Proposition 8.3.1, mirroring the source's proof computation: under the
same hypotheses, for every `t : T` the event `f (X) = t` has probability `1 / |T|`, that is
`μ {ω | f (X ω) = t} = (Fintype.card T : ℝ≥0∞)⁻¹`. -/
theorem hasLaw_uniformOn_of_surjective_regular_apply {Ω : Type u} {S : Type v} {T : Type w}
    [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]
    [DecidableEq T] [MeasurableSingletonClass T] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → S} {f : S → T}
    (hf : Function.Surjective f) (hreg : Function.Regular f) (hfm : Measurable f)
    (hX : HasLaw X (uniformOn (Set.univ : Set S)) μ) (t : T) :
    μ {ω | f (X ω) = t} = (Fintype.card T : ℝ≥0∞)⁻¹ := by
      have hl := hasLaw_uniformOn_of_surjective_regular hf hreg hfm hX
      have hp : MeasurableSet {x : T | x = t} := measurableSet_singleton t
      rw [hl.measure_eq hp]
      change uniformOn (Set.univ : Set T) {t} = _
      rw [uniformOn_univ, Measure.count_singleton t, one_div]

end ProbabilityTheory

end

-- Canonical reuse: the ambient notions named by this proposition.
#check @ProbabilityTheory.uniformOn
#check @ProbabilityTheory.HasLaw
#check @ProbabilityTheory.HasLaw.measure_eq
#check @MeasureTheory.Measure.map
#check @Set.ncard
