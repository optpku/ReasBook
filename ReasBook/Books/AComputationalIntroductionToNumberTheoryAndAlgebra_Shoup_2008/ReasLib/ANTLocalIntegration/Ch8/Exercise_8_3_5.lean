/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_3_5_Resampling
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import Mathlib.Probability.Independence.Basic

/-!
# Exercise 8.3.5 — resampling a uniform variable according to membership in `T`

Source (EXERCISE 8.16): let `X` and `Y` be independent random variables, with `X` uniformly
distributed over a set `S` and `Y` uniformly distributed over a set `T ⊆ S`. Define `Z := X` if
`X ∈ T` and `Z := Y` otherwise. Then `Z` is uniformly distributed over `T`.

The concrete case split `Z = resampleZ T X Y`, the pair map `pairResample T`, and the pair law
`pairLaw μ X Y` live in the directly importable module `Ch8.Exercise_8_3_5_Resampling`. Uniformity
on a finite set is the law `uniformOn T`, and `HasLaw X (uniformOn T) μ` is the equation
`μ.map X = uniformOn T`. The source conclusions are stated atomically:

* `resampleZ_uniformOn` (the labeled entry): for every `s ∈ T`, the point mass of `Z` at `s` is
  `1 / |T|`, i.e. `μ {ω | Z ω = s} = 1 / Fintype.card T`;
* `resampleZ_uniformOn_law`: the law of `Z` is `uniformOn T`;
* `resampleZ_uniformOn_apply`: the value of `uniformOn T` on a singleton of `T`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u v

@[expose] public section

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Exercise 8.3.5 (1): let `X` and `Y` be independent random variables on a probability space,
with `X` uniformly distributed over a finite nonempty set `S` and `Y` uniformly distributed over a
finite nonempty set `T ⊆ S`, and define `Z := X` if `X ∈ T` and `Z := Y` otherwise. Then for every
`s ∈ T`, the point mass of `Z` at `s` is `1 / |T|`. -/
theorem resampleZ_uniformOn {S : Type v} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite S] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Set S}
    [DecidablePred (fun x : S ↦ x ∈ T)] [Fintype T] [Nonempty T] {X Y : Ω → S}
    (hX : Measurable X) (hY : Measurable Y)
    (hXlaw : HasLaw X (uniformOn (Set.univ : Set S)) μ) (hYlaw : HasLaw Y (uniformOn T) μ)
    (hind : IndepFun X Y μ) {s : S} (hs : s ∈ T) :
    μ (rvEvent (resampleZ T X Y) s) = 1 / (Fintype.card T : ℝ≥0∞) := sorry

/-- Exercise 8.3.5 (2): under the hypotheses of the exercise, the resampled variable `Z` is
uniformly distributed over `T`, i.e. its law is `uniformOn T`. -/
theorem resampleZ_uniformOn_law {S : Type v} [MeasurableSpace S] [MeasurableSingletonClass S]
    [Finite S] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : Set S} [Finite T]
    [Nonempty T] [DecidablePred (fun x : S ↦ x ∈ T)] {X Y : Ω → S}
    (hX : Measurable X) (hY : Measurable Y)
    (hXlaw : HasLaw X (uniformOn (Set.univ : Set S)) μ) (hYlaw : HasLaw Y (uniformOn T) μ)
    (hind : IndepFun X Y μ) : HasLaw (resampleZ T X Y) (uniformOn T) μ := sorry

/-- Exercise 8.3.5 (3): the uniform law on `T` gives each `s ∈ T` the value `1 / |T|`; this is the
point-mass bridge used by the point-mass form of the exercise. -/
theorem resampleZ_uniformOn_apply {S : Type v} [MeasurableSpace S] [MeasurableSingletonClass S]
    {T : Set S} [Fintype T] {s : S} (hs : s ∈ T) :
    (uniformOn T) {s} = 1 / (Fintype.card T : ℝ≥0∞) := sorry
