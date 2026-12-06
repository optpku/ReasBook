/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Proposition_8_3_1

/-!
# Theorem 8.3.1: the uniform distribution pushes forward along a surjective regular map

The lead-in to §8.3 "Random variables" of *A Computational Introduction to Number Theory and
Algebra*, printed there as Theorem 8.4 and labeled `Theorem 8.3.1` in this pipeline. If `f : S → T`
is a surjective, regular function between finite nonempty sets and the random variable `X : Ω → S`
is uniformly distributed over `S`, then `f (X)` is uniformly distributed over `T`.

The reusable primitive `Function.Regular` and the core uniform pushforward
`map_uniformOn_eq_uniformOn_of_surjective_regular` live in
`Ch8/Proposition_8_3_1_Regular.lean`, and the `HasLaw` statement plus its point-mass companion live
in `Ch8/Proposition_8_3_1.lean`. This file keeps a thin, label-anchored source-facing restatement of
that `HasLaw` form for the current item, together with a canonical-reuse block.
-/

open MeasureTheory ProbabilityTheory

universe u v w

set_option linter.unusedFintypeInType false

@[expose] public section

namespace ProbabilityTheory

/-- Theorem 8.3.1 (printed in the source as Theorem 8.4).

Suppose `f : S → T` is a surjective, regular function between finite nonempty sets, meaning every
element of the image of `f` has the same number of pre-images, and that the random variable
`X : Ω → S` is uniformly distributed over `S`, i.e. `HasLaw X (uniformOn Set.univ) μ`. Then `f (X)`
is uniformly distributed over `T`:

`HasLaw (fun ω ↦ f (X ω)) (uniformOn Set.univ) μ`.

This is the source-facing `HasLaw` restatement of the canonical owner
`hasLaw_uniformOn_of_surjective_regular`. -/
theorem theorem_8_3_1_hasLaw_uniformOn_of_surjective_regular {Ω : Type u} {S : Type v} {T : Type w}
    [MeasurableSpace Ω]
    [MeasurableSpace S] [MeasurableSpace T] [Fintype S] [Fintype T] [Nonempty S] [Nonempty T]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → S} {f : S → T} (hf : Function.Surjective f)
    (hreg : Function.Regular f) (hfm : Measurable f)
    (hX : HasLaw X (uniformOn (Set.univ : Set S)) μ) :
    HasLaw (fun ω ↦ f (X ω)) (uniformOn (Set.univ : Set T)) μ := by
      have hl : HasLaw f (uniformOn (Set.univ : Set T)) (uniformOn (Set.univ : Set S)) :=
        ⟨hfm.aemeasurable, map_uniformOn_eq_uniformOn_of_surjective_regular hf hreg hfm⟩
      exact hl.fun_comp hX

end ProbabilityTheory

end

-- Canonical reuse: the existing formalization of this item's mathematics.
#check @ProbabilityTheory.hasLaw_uniformOn_of_surjective_regular
#check @ProbabilityTheory.hasLaw_uniformOn_of_surjective_regular_apply
#check @Function.Regular
#check @ProbabilityTheory.map_uniformOn_eq_uniformOn_of_surjective_regular
#check @ProbabilityTheory.uniformOn
#check @ProbabilityTheory.HasLaw
