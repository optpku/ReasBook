/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.HasLaw
public import Mathlib.Data.ENNReal.BigOperators

/-!
# Joint laws of finite families and uniform product laws

For a finite family of random variables `X : ∀ i, Ω → S i`, the law of the tuple
`ω ↦ fun i ↦ X i ω` is the pushforward `μ.map (fun ω i ↦ X i ω)`, owned here by
`ProbabilityTheory.familyFinLaw`. When each `S i` is a finite nonempty type, the uniform law on the
product `∀ i, S i` is the product of the uniform laws on the coordinates, owned by
`ProbabilityTheory.uniformPI`.

`uniformPI` is defined on the dependent function type `∀ i, S i`. Unlike `MeasureSpace.pi`, it does
not replace the fiber dependent on `i` by a common coordinate type, so `uniformPI` and
`familyFinLaw` live on the same space.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace ProbabilityTheory

universe u v

variable {n : ℕ} {Ω : Type u} {S : Fin n → Type v}

/-- The joint law of the finite family `X : ∀ i, Ω → S i`: the tuple map
`ω ↦ fun i ↦ X i ω` pushes `μ` forward to a measure on the product `∀ i, S i`. This is the
concrete data owner of the source's distribution of `(X 1, …, X n)`. -/
noncomputable def familyFinLaw [MeasurableSpace Ω] [∀ i, MeasurableSpace (S i)]
    (μ : Measure Ω) (X : ∀ i, Ω → S i) : Measure (∀ i, S i) :=
  μ.map fun ω i ↦ X i ω

/-- Defining equation of `familyFinLaw`: it is the pushforward of `μ` along the tuple map. -/
theorem familyFinLaw_def [MeasurableSpace Ω] [∀ i, MeasurableSpace (S i)]
    (μ : Measure Ω) (X : ∀ i, Ω → S i) :
    familyFinLaw μ X = μ.map (fun ω i ↦ X i ω) := by rfl

/-- The uniform law on the product `∀ i, S i` of finite nonempty value sets: the product measure of
the uniform distributions `PMF.uniformOfFintype (S i)`. This is the concrete data owner of the
source's uniform distribution over `S 1 × ⋯ × S n`. -/
noncomputable def uniformPI [∀ i, MeasurableSpace (S i)] [∀ i, Fintype (S i)]
    [∀ i, Nonempty (S i)] : Measure (∀ i, S i) :=
  Measure.pi fun i ↦ (PMF.uniformOfFintype (S i)).toMeasure

/-- Defining equation of `uniformPI`: it is the product of the uniform laws on the coordinates. -/
theorem uniformPI_def [∀ i, MeasurableSpace (S i)] [∀ i, Fintype (S i)]
    [∀ i, Nonempty (S i)] :
    (@uniformPI n S _ _ _) = Measure.pi (fun i ↦ (PMF.uniformOfFintype (S i)).toMeasure) := by rfl

/-- Product-mass formula for `uniformPI`: on a measurable product rectangle the uniform product law
has mass `∏ i, (PMF.uniformOfFintype (S i)).toMeasure (t i)`. -/
theorem uniformPI_apply_pi [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)]
    (t : ∀ i, Set (S i)) (ht : ∀ i, MeasurableSet (t i)) :
    (@uniformPI n S _ _ _) (Set.univ.pi t) =
      ∏ i, (PMF.uniformOfFintype (S i)).toMeasure (t i) :=
  Measure.pi_pi _ _

/-- The coordinate projection of the joint law of `X` is the law of `X i`:
`(familyFinLaw μ X).map (Function.eval i) = μ.map (X i)`. -/
theorem marginal_familyFinLaw [MeasurableSpace Ω] [∀ i, MeasurableSpace (S i)]
    (μ : Measure Ω) (X : ∀ i, Ω → S i) (hX : ∀ i, Measurable (X i)) (i : Fin n) :
    (familyFinLaw μ X).map (Function.eval i) = μ.map (X i) := by
  rw [familyFinLaw, Measure.map_map (measurable_pi_apply i) (measurable_pi_lambda _ hX)]
  rfl

/-- Every coordinate projection of the uniform product law `uniformPI S` is the uniform law on that
coordinate: `(@uniformPI n S _ _ _).map (Function.eval i) = (PMF.uniformOfFintype (S i)).toMeasure`. -/
theorem marginal_uniformPI [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] (i : Fin n) :
    (@uniformPI n S _ _ _).map (Function.eval i) = (PMF.uniformOfFintype (S i)).toMeasure :=
  (measurePreserving_eval _ i).map_eq

/-- Each singleton of the uniform product law has mass `∏ i, 1 / card (S i)`. -/
theorem uniformPI_singleton [∀ i, MeasurableSpace (S i)] [∀ i, MeasurableSingletonClass (S i)]
    [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] (s : ∀ i, S i) :
    (@uniformPI n S _ _ _) {s} = ∏ i, (Fintype.card (S i) : ℝ≥0∞)⁻¹ := by
  rw [uniformPI, Measure.pi_singleton]
  apply Finset.prod_congr rfl
  intro i _
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]

end ProbabilityTheory

#check @ProbabilityTheory.familyFinLaw
#check @ProbabilityTheory.uniformPI
#check @ProbabilityTheory.marginal_familyFinLaw
#check @MeasureTheory.Measure.pi_pi
#check @MeasureTheory.Measure.pi_map_eval
#check @PMF.uniformOfFintype
