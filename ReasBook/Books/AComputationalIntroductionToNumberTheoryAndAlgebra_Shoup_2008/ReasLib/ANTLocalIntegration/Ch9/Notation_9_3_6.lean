/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch9.Notation_9_3_5_UniformSampler

/-!
# Notation 9.3.6: the uniform sampler `y ← T` for a general finite non-empty set `T`

Notation 9.3.6 of the source generalizes the interval notation `y ← {m₁, …, m₂}` to an arbitrary
finite, non-empty set `T` for which an efficient algorithm with uniformly distributed output over
`T` is available; the execution of that algorithm, assigning its random result to `y`, is written
`y ← T`.

The notation introduces no new mathematical owner: it is the same bundled structure
`UniformSampler Ω` of `Ch9.Notation_9_3_5_UniformSampler`, i.e. a generator `generator : Ω → Y`
(one execution of the algorithm, the assignment `y ← …`), a finite non-empty `support : Set Y`
(the set `T`), the execution probability measure `P`, and the `Prop`-valued uniform law
`isUniform` that the generator has the law `PMF.uniformOfFinset` on the support. The source's
finite and non-empty hypotheses on `T` are the fields `support_finite` and `support_nonempty`,
and its uniformity requirement is `hasLaw_toPMF` / `map_generator_eq_toPMF`.

The source-facing constructor `uniformSampler` builds `y ← T` from the concrete data of the
notation: a finite non-empty set `T`, a generator `g`, and the uniformity law of `g` on `T`. The
source also calls the algorithm *efficient* but specifies no computational model or complexity
bound; no complexity field is invented, and the formal owner keeps exactly the probability
semantics of the notation.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

universe u v

variable {Ω : Type u} [MeasurableSpace Ω]

/-- Notation 9.3.6: for any finite, non-empty set `T` for which there is an efficient algorithm
whose output is uniformly distributed over `T`, the execution of that algorithm, assigning its
result to `y`, is denoted `y ← T`. Formally, a sampler `y ← T` is the bundled
`UniformSampler Ω` built from a generator `g` (one execution of the algorithm producing `y`), a
finite non-empty `T : Set Y`, an execution probability measure `P`, and the `Prop`-valued
uniformity law that `g` has the law `PMF.uniformOfFinset` on `T`. The source's efficiency
requirement is not formalized because no computational model is specified. -/
def uniformSampler {Y : Type v} [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) (T : Set Y) (hT : T.Finite) (hne : T.Nonempty) (g : Ω → Y)
    (hunif : HasLaw g
      (PMF.uniformOfFinset hT.toFinset (hT.toFinset_nonempty.mpr hne)).toMeasure P) :
    UniformSampler Ω :=
  UniformSampler.ofFinset hP T hT hne g hunif

/-- The total mass of the execution measure of the sampler `y ← T` of Notation 9.3.6 is one: the
notation is executed under a probability measure, as the source's random output requires. -/
theorem uniformSampler_P_univ {Y : Type v} [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) (T : Set Y) (hT : T.Finite) (hne : T.Nonempty) (g : Ω → Y)
    (hunif : HasLaw g
      (PMF.uniformOfFinset hT.toFinset (hT.toFinset_nonempty.mpr hne)).toMeasure P) :
    (uniformSampler hP T hT hne g hunif).P Set.univ = 1 :=
  sorry

/-- The uniformity clause of Notation 9.3.6: the generator of `y ← T` is uniformly distributed
over `T`, with law `PMF.uniformOfFinset` on the finite non-empty set `T`. -/
theorem uniformSampler_isUniform {Y : Type v} [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) (T : Set Y) (hT : T.Finite) (hne : T.Nonempty) (g : Ω → Y)
    (hunif : HasLaw g
      (PMF.uniformOfFinset hT.toFinset (hT.toFinset_nonempty.mpr hne)).toMeasure P) :
    HasLaw (uniformSampler hP T hT hne g hunif).generator
      (PMF.uniformOfFinset hT.toFinset (hT.toFinset_nonempty.mpr hne)).toMeasure
      (uniformSampler hP T hT hne g hunif).P :=
  sorry

/-- The set `T` of the sampler `y ← T` of Notation 9.3.6 is finite. -/
theorem uniformSampler_support_finite {Y : Type v} [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) (T : Set Y) (hT : T.Finite) (hne : T.Nonempty) (g : Ω → Y)
    (hunif : HasLaw g
      (PMF.uniformOfFinset hT.toFinset (hT.toFinset_nonempty.mpr hne)).toMeasure P) :
    (uniformSampler hP T hT hne g hunif).support.Finite :=
  sorry

/-- The set `T` of the sampler `y ← T` of Notation 9.3.6 is non-empty. -/
theorem uniformSampler_support_nonempty {Y : Type v} [MeasurableSpace Y] [MeasurableSingletonClass Y] {P : Measure Ω}
    (hP : IsProbabilityMeasure P) (T : Set Y) (hT : T.Finite) (hne : T.Nonempty) (g : Ω → Y)
    (hunif : HasLaw g
      (PMF.uniformOfFinset hT.toFinset (hT.toFinset_nonempty.mpr hne)).toMeasure P) :
    (uniformSampler hP T hT hne g hunif).support.Nonempty :=
  sorry

/-- Round-trip bridge of Notation 9.3.6: the finite non-empty support and the uniform generator
of a bundled sampler are exactly the constructing data of a sampler `y ← T`, so the bundled
sampler is `uniformSampler` applied to its own data. -/
theorem uniformSampler_roundtrip (S : UniformSampler Ω) [MeasurableSingletonClass S.Y] :
    uniformSampler S.isProbabilityMeasure S.support S.support_finite S.support_nonempty
      S.generator S.isUniform = S :=
  sorry

#check UniformSampler
#check UniformSampler.ofFinset
#check UniformSampler.support
#check UniformSampler.support_finite
#check UniformSampler.support_nonempty
#check UniformSampler.generator
#check UniformSampler.isUniform
#check UniformSampler.toPMF
#check UniformSampler.hasLaw_toPMF
#check UniformSampler.map_generator_eq_toPMF
#check PMF.uniformOfFinset

end
