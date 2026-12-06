/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Probability.Uniform
public import Mathlib.Probability.Distributions.Uniform

/-!
# Example 8.1.2 — the uniform distribution on a finite set

More generally, if `Ω` is any non-empty, finite set, and `P(ω) := 1/|Ω|` for all `ω ∈ Ω`, then
`P` is called the *uniform distribution* on `Ω`.

In Lean the sample space `Ω` is a type parameter, the finite/non-empty hypotheses are the
typeclass context `[Fintype Ω] [Nonempty Ω]`, the concrete carrier is the measure
the discrete measure `uniformOn Set.univ`, and the definitional content `P(ω) = 1/|Ω|` is read through
`ProbabilityTheory.uniformOn_univ_singleton`. The naming "`P` is called the uniform distribution
on `Ω`" is owned by the predicate `ProbabilityTheory.IsUniform`, characterized by
`ProbabilityTheory.IsUniform.spec`. The reusable primitives live in
`ReasLib/Probability/Uniform.lean`.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

/-
Example 8.1.2 is pure canonical reuse of the reusable primitives in
`ReasLib/Probability/Uniform.lean`. Its source content — `P(ω) = 1/|Ω|` on a non-empty finite `Ω`,
with `P` called the uniform distribution on `Ω` — is owned by the naming predicate
`ProbabilityTheory.IsUniform`, its specification `ProbabilityTheory.IsUniform.spec`, and the
point-mass and event-mass lemmas `ProbabilityTheory.uniformOn_univ_singleton` and
`ProbabilityTheory.uniformOn_univ_finset`; the fact that `uniformOn Set.univ` is a probability
measure on a non-empty finite `Ω` is the instance
`ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ_of_fintype`. Rather than duplicate
those statements, the labeled entry is the following canonical `#check` block: for a non-empty
finite set `Ω`, the map `P(ω) = 1/|Ω|` is the uniform distribution on `Ω`.
-/
#check (ProbabilityTheory.IsUniform :
  ∀ {Ω : Type} [MeasurableSpace Ω], Measure Ω → Prop)
#check (ProbabilityTheory.IsUniform.spec :
  ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω),
    ProbabilityTheory.IsUniform P ↔ P = ProbabilityTheory.uniformOn (Set.univ : Set Ω))
#check (ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ_of_fintype :
  ∀ {Ω : Type} [MeasurableSpace Ω] [Fintype Ω] [Nonempty Ω],
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set Ω)))
#check (ProbabilityTheory.uniformOn_univ_singleton :
  ∀ {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Ω] [Nonempty Ω] (ω : Ω),
    ProbabilityTheory.uniformOn (Set.univ : Set Ω) {ω} = 1 / (Fintype.card Ω : ℝ≥0∞))
#check (ProbabilityTheory.uniformOn_univ_finset :
  ∀ {Ω : Type} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Ω] [DecidableEq Ω] (s : Finset Ω),
    ProbabilityTheory.uniformOn (Set.univ : Set Ω) (s : Set Ω)
      = s.card / (Fintype.card Ω : ℝ≥0∞))

/-- The uniform probability mass function on any nonempty finite set assigns mass `1 / |Ω|`
to every outcome. This is the source's sample space, with no choice of sigma algebra. -/
theorem uniformFiniteOutcomeMass {Ω : Type*} [Fintype Ω] [Nonempty Ω] (ω : Ω) :
    PMF.uniformOfFintype Ω ω = 1 / (Fintype.card Ω : ℝ≥0∞) := by
  rw [PMF.uniformOfFintype_apply, one_div]
