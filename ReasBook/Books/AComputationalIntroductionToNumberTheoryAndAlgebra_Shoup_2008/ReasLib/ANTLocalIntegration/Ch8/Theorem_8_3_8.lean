/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

/-!
# Theorem 8.3.8: coordinates of a product distribution are independent

Source Theorem 8.11 of §8.3 (file label `Theorem 8.3.8`). Let `P = P₁ ⋯ Pₙ` be the product
of probability distributions `P i` on sample spaces `Ω i`, so that `P` lives on the product
space `Ω₁ × ⋯ × Ωₙ`. For each `i`, let `X i` be the random variable projecting on the `i`-th
coordinate. Then `{X i}_{i = 1}^{n}` is mutually independent, and for each `i` the distribution
of `X i` is `P i`.

The product law is `Measure.pi P` on the function space `(i : ι) → Ω i`, and the coordinate
family is the explicit projection `fun i (ω : ∀ j, Ω j) ↦ ω i`. "Mutually independent" is
mathlib's `ProbabilityTheory.iIndepFun` and "the distribution of `X i` is `P i`" is
`ProbabilityTheory.HasLaw`. The index type is an arbitrary finite `ι`, and each `P i` is an
arbitrary probability measure (no finiteness of `Ω i` is required).
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {ι : Type v} {Ω : ι → Type w} [Fintype ι] [∀ i, MeasurableSpace (Ω i)]
  (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]

/-- Theorem 8.3.8 (1) (source Theorem 8.11), mutual-independence clause: for the product
distribution `Measure.pi P` on `(i : ι) → Ω i`, the coordinate projections
`fun i (ω : ∀ j, Ω j) ↦ ω i` form a mutually independent family. -/
theorem theorem_8_3_8_iIndepFun_coord_pi :
    iIndepFun (fun i (ω : ∀ j, Ω j) ↦ ω i) (Measure.pi P) := by
  exact iIndepFun_pi (X := fun i => id) (μ := P) (fun _ => measurable_id.aemeasurable)

/-- Theorem 8.3.8 (2) (source Theorem 8.11), distribution clause: under the product
distribution `Measure.pi P`, for every `i` the coordinate projection `fun (ω : ∀ j, Ω j) ↦ ω i`
has distribution `P i`. -/
theorem theorem_8_3_8_hasLaw_coord_pi (i : ι) :
    HasLaw (fun (ω : ∀ j, Ω j) ↦ ω i) (P i) (Measure.pi P) :=
  (measurePreserving_eval P i).hasLaw

/-- Theorem 8.3.8 (source Theorem 8.11), joint-law view: under the product distribution, the
law of the vector of all coordinate projections is again `Measure.pi P`. -/
theorem theorem_8_3_8_jointLaw_coord_pi :
    (Measure.pi P).map (fun (ω : ∀ j, Ω j) (j : ι) ↦ ω j) = Measure.pi P := by
  exact Measure.map_id

end ProbabilityTheory
