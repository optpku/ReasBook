/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_2_Distribution
public import Mathlib.Probability.Independence.Basic

/-!
# Factorization of full-assignment singleton masses

The source's Theorem 8.8 is proved as Theorem 8.3.5 of the book. For a finite nonempty family of
random variables `X i : Ω → S i`, the hypothesis is that every full assignment `s : ∀ i, S i`
satisfies

  `μ (⋂ i, rvEvent (X i) (s i)) = ∏ i, μ (rvEvent (X i) (s i))`,

i.e. the probability of the joint event that each `X i` takes the value `s i` factors as the product
of the marginal probabilities. The conclusion is mutual independence, mathlib's
`ProbabilityTheory.iIndepFun X μ`, whose finite-family joint-law characterization is
`iIndepFun_iff_map_fun_eq_pi_map`.

The singleton masses are stated directly through `rvEvent`; the product-law reading is supplied
separately by the `rvDist` bridge, in the direction of the source hypothesis, rather than by
introducing a new tuple-valued random variable.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

@[expose] public section

namespace ProbabilityTheory

variable {ι : Type*} {Ω : Type*} {S : ι → Type*}
  [Fintype ι] [MeasurableSpace Ω] [∀ i, MeasurableSpace (S i)]
  [∀ i, MeasurableSingletonClass (S i)]
  {X : ∀ i, Ω → S i} {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem full_assignment_law
    [∀ i, Finite (S i)] (hX : ∀ i, AEMeasurable (X i) μ)
    (hjoint : ∀ s : ∀ i, S i,
      μ (⋂ i, rvEvent (X i) (s i)) = ∏ i, μ (rvEvent (X i) (s i))) :
    μ.map (fun ω i ↦ X i ω) = Measure.pi (fun i ↦ μ.map (X i)) := by
  apply Measure.ext_of_singleton
  intro s
  have jointEvent : (fun (ω : Ω) i => X i ω) ⁻¹' {s} = ⋂ i, rvEvent (X i) (s i) := by
    ext ω
    simp [rvEvent, funext_iff]
  rw [Measure.map_apply_of_aemeasurable (aemeasurable_pi_lambda _ hX)
    (measurableSet_singleton s), Measure.pi_singleton, jointEvent, hjoint]
  apply Finset.prod_congr rfl
  intro i _
  exact (Measure.map_apply_of_aemeasurable (hX i) (measurableSet_singleton (s i))).symm

/-- Theorem 8.3.5 (source Theorem 8.8). Let `{(X i)}_{i ∈ I}` be a finite nonempty family of
measurable random variables. Suppose that for every assignment `s : ∀ i, S i` of values to the
family,

  `μ (⋂ i, rvEvent (X i) (s i)) = ∏ i, μ (rvEvent (X i) (s i))`,

i.e. the probability of the joint event `⋂ i, (X i = s i)` equals the product of the probabilities
`μ (rvEvent (X i) (s i)) = P[X i = s i]`. Then `{(X i)}_{i ∈ I}` is mutually independent, i.e.
`iIndepFun X μ`.

The index type is an arbitrary finite nonempty `ι` (the source's finite `I`); the measure `μ` is the
source's probability `P`. -/
theorem theorem_8_3_5_indepFun_of_joint_singleton_product
    [∀ i, Finite (S i)] (hX : ∀ i, Measurable (X i))
    (hjoint : ∀ s : ∀ i, S i,
      μ (⋂ i, rvEvent (X i) (s i)) = ∏ i, μ (rvEvent (X i) (s i))) :
    iIndepFun X μ := by
  have aeX : ∀ i, AEMeasurable (X i) μ := fun i => (hX i).aemeasurable
  exact (iIndepFun_iff_map_fun_eq_pi_map aeX).2 (full_assignment_law aeX hjoint)

section DistributionBridge

/-- Bridge from Theorem 8.3.5 to the product joint law: for a probability mass function
`p : PMF Ω` and a dependent family of value types `S i`, if every full assignment
`s : ∀ i, S i` satisfies the singleton product hypothesis
`μ (⋂ i, rvEvent (X i) (s i)) = ∏ i, μ (rvEvent (X i) (s i))` for the probability measure
`μ = p.toMeasure`, then the joint law of the family is the product of the coordinate pushforward
laws,
`μ.map (fun ω i ↦ X i ω) = Measure.pi (fun i ↦ μ.map (X i))`.

The finiteness `∀ i, Finite (S i)` records the source's finite assignment table over the value
types; `Measure.pi` itself does not require it. The hypothesis `hX` states that each coordinate is
almost-everywhere measurable under `μ`, the measurability needed for the joint law and for the
canonical characterization `iIndepFun_iff_map_fun_eq_pi_map`. The identity is derived in the
direction of the source hypothesis, not from independence. The equality `hμ` is the source's
identification of the probability `P` with the law of `p`. -/
theorem theorem_8_3_5_map_fun_eq_pi_map_of_joint_singleton_product
    {S : ι → Type u} [∀ i, MeasurableSpace (S i)]
    [∀ i, MeasurableSingletonClass (S i)] [∀ i, Finite (S i)]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (p : PMF Ω) {X : ∀ i, Ω → S i}
    (hX : ∀ i, AEMeasurable (X i) μ)
    (hμ : p.toMeasure = μ)
    (hjoint : ∀ s : ∀ i, S i,
      μ (⋂ i, rvEvent (X i) (s i)) = ∏ i, μ (rvEvent (X i) (s i))) :
    μ.map (fun ω i ↦ X i ω) = Measure.pi (fun i ↦ μ.map (X i)) :=
  full_assignment_law hX hjoint


end DistributionBridge

end ProbabilityTheory
