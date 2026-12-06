/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.UniformOn

/-!
# The uniform distribution on a finite set

For a non-empty finite set `Ω`, the uniform distribution assigns to every `ω ∈ Ω` the
probability `P ω = 1/|Ω|`. Mathlib owns this law as the counting measure conditioned on all of
`Ω`, `uniformOn Set.univ`. The predicate `IsUniform` records that a measure is the uniform
distribution on `Ω`, its specification `IsUniform.spec` reads the defining equality, the
`Fintype`-keyed instance `instIsProbabilityMeasure_uniformOn_univ_of_fintype` records that
`uniformOn Set.univ` is a probability measure when `Ω` is a non-empty finite type, and the value
lemmas `uniformOn_univ_singleton` and `uniformOn_univ_finset` read the point mass and event mass
concretely.

The carrier is the explicit measure `uniformOn Set.univ`; `Ω` is a bare type parameter.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

namespace ProbabilityTheory

/-- A measure `P` on `Ω` is *the uniform distribution on `Ω`* exactly when `P` equals the uniform
measure `uniformOn Set.univ`.

The predicate is stated over a bare `Measure Ω` and therefore carries no `Fintype`/`Nonempty`
content on its own; when the point-mass characterization `P(ω) = 1/|Ω|` is needed, combine it
with the discrete finite context `[MeasurableSingletonClass Ω] [Fintype Ω] [Nonempty Ω]`
of `uniformOn_univ_singleton`. Every subset of the source’s finite sample space is an event. -/
def IsUniform {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) : Prop :=
  P = uniformOn (Set.univ : Set Ω)

/-- Characterization of the uniform distribution: `P` is uniform on `Ω` exactly when `P` equals
the uniform measure `uniformOn Set.univ`. -/
theorem IsUniform.spec {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) :
    IsUniform P ↔ P = uniformOn (Set.univ : Set Ω) := sorry

/-- The uniform measure `uniformOn Set.univ` is a probability measure when `Ω` is a non-empty
finite type. This `Fintype`-keyed instance is the one consumed in contingency-table and
counting settings; it coexists with, and does not replace, the mathlib `Finite`-keyed instance
`instIsProbabilityMeasure_uniformOn_univ`. -/
instance instIsProbabilityMeasure_uniformOn_univ_of_fintype {Ω : Type u} [MeasurableSpace Ω]
    [Fintype Ω] [Nonempty Ω] : IsProbabilityMeasure (uniformOn (Set.univ : Set Ω)) :=
  ProbabilityTheory.instIsProbabilityMeasure_uniformOn_univ

/-- Point-mass reading of the uniform distribution: it assigns to each outcome `ω ∈ Ω` the
probability `P(ω) = 1/|Ω|`. -/
theorem uniformOn_univ_singleton {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Ω] [Nonempty Ω] (ω : Ω) :
    uniformOn (Set.univ : Set Ω) {ω} = 1 / (Fintype.card Ω : ℝ≥0∞) := by
  rw [uniformOn_univ, Measure.count_apply (measurableSet_singleton ω)]
  simp

/-- Event reading of the uniform distribution: a finite event `s ⊆ Ω` carries the probability
`P(s) = #s/|Ω|`. -/
theorem uniformOn_univ_finset {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype Ω] [DecidableEq Ω] (s : Finset Ω) :
    uniformOn (Set.univ : Set Ω) (s : Set Ω) = s.card / (Fintype.card Ω : ℝ≥0∞) := by
  rw [uniformOn_univ, Measure.count_apply_finset]

end ProbabilityTheory
