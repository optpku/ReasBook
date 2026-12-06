/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn
public import Mathlib.Probability.HasLaw
public import Mathlib.Data.Fintype.Card

/-!
# Bit-indexed linear combinations of a random family

For a family of random variables `X : Ω → Fin n → Bool → G` and a bit tuple `β : Fin n → Bool`,
Exercise 8.3.8 considers the sum `Y_β := ∑ i, X ω i (β i)`, owned here as
`LinearCombination X β`. This module also owns the two reusable inputs behind the exercise's
claims: the coordinate selection `bitDecoding β i = (i, β i)` of the source index set
`{0,…,n-1} × B`, and the joint law of an injectively selected subfamily of mutually independent
uniform variables.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

@[expose] public section

namespace ProbabilityTheory

universe u v w

variable {Ω : Type u} {G : Type v}

/-- The source family of Exercise 8.3.8: `LinearCombination X β` is the random variable
`Y_β = ∑ i, X · i (β i)`. -/
noncomputable def LinearCombination [MeasurableSpace Ω] [AddCommGroup G] {n : ℕ}
    (X : Ω → Fin n → Bool → G) (β : Fin n → Bool) : Ω → G :=
  fun ω ↦ ∑ i : Fin n, X ω i (β i)

/-- Reading of `LinearCombination`: `LinearCombination X β ω = ∑ i, X ω i (β i)`. -/
theorem LinearCombination_apply [MeasurableSpace Ω] [AddCommGroup G] {n : ℕ}
    (X : Ω → Fin n → Bool → G) (β : Fin n → Bool) (ω : Ω) :
    LinearCombination X β ω = ∑ i : Fin n, X ω i (β i) :=
  rfl

/-- The source selection of components: `bitDecoding β i = (i, β i)` is the pair sitting at
coordinate `i` of the bit tuple `β`. -/
def bitDecoding {n : ℕ} : (Fin n → Bool) → (Fin n → Fin n × Bool) :=
  fun β i ↦ (i, β i)

/-- Reading of the selection: `bitDecoding β i = (i, β i)`. -/
theorem bitDecoding_apply {n : ℕ} (β : Fin n → Bool) (i : Fin n) :
    bitDecoding β i = (i, β i) :=
  rfl

/-- Distinct bit tuples select distinct subfamilies of `{X_{ib}}`; the source index set
`B^{×n}` embeds in the set of `n`-element selections from `{0,…,n-1} × B`. -/
theorem bitDecoding_injective {n : ℕ} :
    Function.Injective (bitDecoding (n := n)) := by
  intro β β' h
  funext i
  exact congrArg Prod.snd (congrFun h i)

/-- Cardinality form of `Nontrivial`: a finite type with at least two elements is nontrivial. -/
theorem nontrivial_of_two_le_card [Fintype G] (h : 2 ≤ Fintype.card G) : Nontrivial G := by
  have h2 : 1 < Fintype.card G := by omega
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card h2
  exact ⟨a, b, hab⟩

section JointLaw

variable [MeasurableSpace Ω] [MeasurableSpace G] [AddCommGroup G] [Finite G]
  [MeasurableSingletonClass G] [MeasurableAdd₂ G] [Nonempty G]

/-- Uniform joint-law lemma: if `{X_{ib}}` is a mutually independent family of random variables
uniformly distributed over a finite abelian group `G`, and `ι : κ → Fin n × Bool` selects
distinct components, then the selected tuple `ω ↦ fun k ↦ X (ι k).1 (ι k).2 ω` is uniformly
distributed over the product space `κ → G`. -/
theorem uniformJointLaw_of_injective {κ : Type w} [Finite κ] {n : ℕ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → Fin n → Bool → G}
    (hX : iIndepFun (fun p : Fin n × Bool ↦ fun ω ↦ X ω p.1 p.2) μ)
    (hXu : ∀ p : Fin n × Bool, HasLaw (fun ω ↦ X ω p.1 p.2) (uniformOn Set.univ) μ)
    {ι : κ → Fin n × Bool} (hι : Function.Injective ι) :
    HasLaw (fun ω k ↦ X ω (ι k).1 (ι k).2)
      (uniformOn (Set.univ : Set (κ → G))) μ := sorry

/-- Source-encoded joint law: for the selection `bitDecoding β` the tuple of components
`fun ω i ↦ X ω i (β i)` is uniform on `Fin n → G`. -/
theorem uniformJointLaw_bitDecoding {n : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (X : Ω → Fin n → Bool → G)
    (hX : iIndepFun (fun p : Fin n × Bool ↦ fun ω ↦ X ω p.1 p.2) μ)
    (hXu : ∀ p : Fin n × Bool, HasLaw (fun ω ↦ X ω p.1 p.2) (uniformOn Set.univ) μ)
    (β : Fin n → Bool) :
    HasLaw (fun ω i ↦ X ω i (β i)) (uniformOn (Set.univ : Set (Fin n → G))) μ :=
  uniformJointLaw_of_injective (κ := Fin n) (n := n) (ι := fun i ↦ (i, β i))
    hX hXu (fun _ _ hij ↦ congrArg Prod.fst hij)

end JointLaw

end ProbabilityTheory
